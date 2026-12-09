import FrontierResearch.Lowering.ProducersExamples
import FrontierResearch.Lowering.Inhabitation

/-! Recover an annotated result type from its Fω normal form. At a quantifier,
collect the complete spines at which its new variable is used, then share
duplicates. A successful pass returns a source conversion checked by the kernel.
Failure only reports the limit of this reconstruction procedure. -/
namespace FrontierResearch.Lowering.ProducersReadback

open Problem5 Problem5.Omega
open ProducersSyntax Producers

/-- Infer the unrestricted constructor kind when checking a closed argument
of an observation. Fω permits a function domain of any kind. -/
def infer (d : List Kind) : Ty → Option Kind
  | .var i => d[i]?
  | .arr a b => if infer d a = some .star ∧ infer d b = some .star then some .star else none
  | .all k b => if infer (k :: d) b = some .star then some .star else none
  | .abs k b => (infer (k :: d) b).map (.arr k)
  | .app f a => match infer d f with
    | some (.arr j k) => if infer d a = some j then some k else none
    | _ => none

private theorem infer_complete (h : HasKind d t k) : infer d t = some k := by
  induction h with
  | var hv => exact hv
  | arr _ _ ia ib => simp [infer, ia, ib]
  | all _ ih => simp [infer, ih]
  | abs _ ih => simp [infer, ih]
  | app _ _ ih ia => simp [infer, ih, ia]

private theorem infer_sound (t : Ty) (h : infer d t = some k) : HasKind d t k := by
  induction t generalizing d k with
  | var i => exact .var h
  | arr a b ia ib =>
    by_cases ok : infer d a = some .star ∧ infer d b = some .star
    · obtain rfl : Kind.star = k := by simpa [infer, ok] using h
      exact .arr (ia ok.1) (ib ok.2)
    · simp [infer, ok] at h
  | all j b ih =>
    by_cases ok : infer (j :: d) b = some .star
    · obtain rfl : Kind.star = k := by simpa [infer, ok] using h
      exact .all (ih ok)
    · simp [infer, ok] at h
  | abs j b ih =>
    cases hb : infer (j :: d) b with
    | none => simp [infer, hb] at h
    | some k' =>
      obtain rfl : Kind.arr j k' = k := by simpa [infer, hb] using h
      exact .abs (ih hb)
  | app f a ih ia =>
    cases hf : infer d f with
    | none => simp [infer, hf] at h
    | some fk => cases fk with
      | star => simp [infer, hf] at h
      | arr j k' =>
        by_cases ha : infer d a = some j
        · obtain rfl : k' = k := by simpa [infer, hf, ha] using h
          exact .app (ih hf) (ia ha)
        · simp [infer, hf, ha] at h

theorem infer_iff : infer d t = some k ↔ HasKind d t k := ⟨infer_sound _, infer_complete⟩

private def splitHead : Ty → List Ty → Ty × List Ty
  | .app f a, args => splitHead f (a :: args)
  | t, args => (t, args)

/-- Each occurrence is visited at its complete application. A successful
observation has closed arguments, so no enclosing variable can occur in them. -/
def uses (index : Nat) : Ty → List (List Ty)
  | .arr a b => uses index a ++ uses index b
  | .all _ b => uses (index + 1) b
  | t => match splitHead t [] with
    | (.var i, xs) => if i = index then [xs] else []
    | _ => []

private def parseSpine : (k : Kind) → List Ty → Option (Observation k)
  | .star, [] => some .done
  | .arr j k, a :: as => do
    if ha : infer [] a = some j then
      let rest ← parseSpine k as
      return .arg a (infer_iff.mp ha) rest
    else none
  | _, _ => none

private def readBinder (k : Kind) (body : Ty) : Option Binder := do
  let spines ← (uses 0 body).eraseDups.mapM (parseSpine k)
  return ⟨k, spines.length, spines.get⟩

private def columns : (w : List Binder) → List (Column w)
  | [] => []
  | b :: w => List.ofFn (fun i : Fin b.count => Column.here i) ++ (columns w).map Column.there

private def imported (w : List Binder) (t : Ty) : Option (Code w) :=
  if h : Representability.inferKind [] t = some .star then some (.fixed t (Representability.infer_iff.mp h))
  else none

/-- Prefer a structural code, so its quantifiers can be introduced and
eliminated. A closed F₁ type can also be kept intact as a leaf. -/
private def read (w : List Binder) : Ty → Option (Code w)
  | .arr a b => (do return .arr (← read w a) (← read w b)) <|> imported w (.arr a b)
  | .all k body => (do
    let b ← readBinder k body
    return .all b (← read (b :: w) body)) <|> imported w (.all k body)
  | t => ((columns w).find? (fun i =>
      i.realize .source == t || (ConversionKeys.key ((Code.var i).kinding.1)).val == t)).map Code.var
      <|> imported w t

private def describe (w : List Binder) (normal : Ty) :
    Option {a : Code w // Conv normal (a.realize .source)} := do
  let code ← read w normal
  if direct : normal = code.realize .source then
    return ⟨code, direct ▸ Conv.refl⟩
  else if eq : normal = (ConversionKeys.key code.kinding.1).val then
    return ⟨code, eq ▸ (ConversionKeys.key code.kinding.1).property.2.sym⟩
  else none

/-- A returned code is always convertible to the input on its source side.
The final comparison also covers existing observation tables whose closed
arguments were originally written as β-redexes. -/
def recover (w : List Binder) (ht : HasKind (kinds .source w) t .star) :
    Option {a : Code w // Conv t (a.realize .source)} :=
  let key := ConversionKeys.key ht
  (describe w key.val).map (fun a => ⟨a.val, key.property.2.trans a.property⟩)

/-- The returned code at a specified normal input. Its use in a proof is
justified by giving the normality and conversion proofs in recover_from_normal. -/
def readNormal (w : List Binder) (nf : Ty) : Option (Code w) :=
  (describe w nf).map Subtype.val

private theorem recovered_code (w : List Binder) (h : HasKind (kinds .source w) t .star) :
    (recover w h).map Subtype.val = readNormal w (ConversionKeys.key h).val := by
  simp [recover, readNormal, Option.map_map, Function.comp_def]

/-- Convertible source types give exactly the same optional code in one
world. This includes agreement on failure and on every binder's slot order. -/
theorem recover_conv (w : List Binder)
    (ha : HasKind (kinds .source w) a .star) (hb : HasKind (kinds .source w) b .star)
    (eq : Conv a b) :
    (recover w ha).map Subtype.val = (recover w hb).map Subtype.val := by
  exact (recovered_code w ha).trans ((congrArg (readNormal w)
    ((ConversionKeys.key_eq_iff ha hb).mpr eq)).trans (recovered_code w hb).symm)

private def readTarget (w : List Binder) (nf : Ty) : Option Ty :=
  (describe w nf).map (fun a => a.val.realize .target)

private theorem recovered_target (w : List Binder) (ht : HasKind (kinds .source w) t .star) :
    (recover w ht).map (fun a => a.val.realize .target) =
      (describe w (ConversionKeys.key ht).val).map (fun a => a.val.realize .target) := by
  simp [recover, Option.map_map, Function.comp_def]

private def gather : {n : Nat} → {α : Fin n → Type} →
    ((i : Fin n) → Option (α i)) → Option ((i : Fin n) → α i)
  | 0, _, _ => some (fun i => Fin.elim0 i)
  | _ + 1, _, get => do
    let head ← get 0
    let tail ← gather (fun i => get i.succ)
    return Fin.cases head tail

private theorem gather_all {α : Fin n → Type} (get : (i : Fin n) → Option (α i)) :
    (gather get).isSome = true ↔ ∀ i, (get i).isSome = true := by
  induction n with
  | zero => exact ⟨fun _ i => Fin.elim0 i, fun _ => rfl⟩
  | succ n ih =>
    cases head : get 0 with
    | none =>
      constructor
      · simp [gather, head]
      · intro all
        have atZero := all 0
        simp [head] at atZero
    | some h =>
      cases tail : gather (fun i => get i.succ) with
      | none =>
        constructor
        · simp [gather, head, tail]
        · intro all
          have valid := (ih (fun i => get i.succ)).mpr (fun i => all i.succ)
          simp [tail] at valid
      | some r =>
        constructor
        · intro _
          have valid := (ih (fun i => get i.succ)).mp (by simp [tail])
          exact Fin.cases (by simp [head]) valid
        · intro _
          simp [gather, head, tail]

/-- Build the instance from the supplied source constructor. There is no
manual output list or supplied target derivation. -/
def synthesize (w : List Binder) (b : Binder) (hf : HasKind (kinds .source w) f b.kind) :
    Option (Instance w b) :=
  (gather (fun i => recover w ((b.atColumn i).kinding hf))).map
    (fun results => ⟨f, hf, fun i => (results i).val, fun i => (results i).property⟩)

theorem synthesize_iff (w : List Binder) (b : Binder) (hf : HasKind (kinds .source w) f b.kind) :
    (synthesize w b hf).isSome = true ↔
      ∀ i, (recover w ((b.atColumn i).kinding hf)).isSome = true := by
  simpa only [synthesize, Option.isSome_map] using gather_all (fun i => recover w ((b.atColumn i).kinding hf))

/-- Canonical forms let concrete readbacks be proved in the kernel without
relying on a bound on normalization steps or an external evaluator. -/
private theorem normal_eq (h : HasKind d t k) (hn : ConversionNormal.BetaNormal n) (eq : Conv t n) :
    (ConversionKeys.key h).val = n := by
  obtain ⟨w, left, right⟩ := ConversionCore.convJoin ((ConversionKeys.key h).property.2.sym.trans eq)
  exact (ConversionNormal.normalStarEq (ConversionKeys.key h).property.1 left).symm.trans
    (ConversionNormal.normalStarEq hn right)

/-- A normal form certificate lets callers compute the exact annotation
by kernel reduction, including its binder structure and output type. -/
theorem recover_from_normal (w : List Binder) (ht : HasKind (kinds .source w) t .star)
    (hn : ConversionNormal.BetaNormal n) (eq : Conv t n) :
    (recover w ht).map Subtype.val = readNormal w n :=
  (recovered_code w ht).trans (congrArg (readNormal w) (normal_eq ht hn eq))

private theorem quantified_normal : ConversionNormal.BetaNormal Representability.quantified := by
  have leaf : ConversionNormal.BetaNormal (.app (.var 0) Conversion.identity) :=
    .app .var (.abs .var) (by intro k b h; cases h)
  exact .all (.arr leaf leaf)

/-- The input rejected by the component-preserving test in Q015 is recovered
automatically at the ordinary polymorphic identity type. -/
theorem recovers_nested_output :
    (recover [] Representability.component_kind).map (fun a => a.val.realize .target) = some Rigid.unitTy := by
  have exactNF := normal_eq Representability.component_kind quantified_normal (show
    Conv Representability.component Representability.quantified from .beta)
  calc
    _ = _ := recovered_target [] Representability.component_kind
    _ = readTarget [] Representability.quantified := congrArg (readTarget []) exactNF
    _ = _ := rfl

private def aliases : Ty := .all Rigid.high (.arr
  (.app (.var 0) Conversion.identity) (.app (.var 0) Conversion.expanded))

private theorem aliases_kind : HasKind [] aliases .star :=
  .all (.arr (.app (.var rfl) (omega_closed (F1.Embedding.hasKind_embed Conversion.identity_kind)))
             (.app (.var rfl) (omega_closed (F1.Embedding.hasKind_embed Conversion.expanded_kind))))

/-- β-equivalent input spellings require only one target quantifier. -/
theorem recovers_aliases :
    (recover [] aliases_kind).map (fun a => a.val.realize .target) = some Rigid.unitTy := by
  have eq : Conv aliases Representability.quantified :=
    .all (.arr .refl (.app .refl (F1.Embedding.conv_embed Conversion.convertible_arguments).sym))
  have exactNF := normal_eq aliases_kind quantified_normal eq
  calc
    _ = _ := recovered_target [] aliases_kind
    _ = readTarget [] Representability.quantified := congrArg (readTarget []) exactNF
    _ = _ := rfl

/-- At any argument kind, two convertible closed inputs allow a common
source declaration for identity. Splitting its result into two independent
ordinary variables gives a type with no closed inhabitant in F₁. -/
theorem splitting_aliases_fails (ha : HasKind [] a k) (hb : HasKind [] b k) (eq : Conv a b) :
    HasType [] [] Term.identity (.all (.arr k .star)
      (.arr (.app (.var 0) a) (.app (.var 0) b))) ∧
    (∀ m, ¬ F1.HasType [] [] m Inhabitation.independentType) ∧
    F1.HasType [] [] Term.identity Rigid.unitTy := by
  have left : HasKind [.arr k .star] (.app (.var 0) a) .star := .app (.var rfl) (omega_closed ha)
  have right : HasKind [.arr k .star] (.app (.var 0) b) .star := .app (.var rfl) (omega_closed hb)
  exact ⟨.gen (.lam left (.conv (.var rfl left) (.app .refl eq) right)),
    Inhabitation.no_closed_independent, Inhabitation.positive_identity⟩

/-- Here the g passed to H is locally bound below H. It is not a closed
observation and remains visible in the normal form. -/
def openInput : Ty := .all Rigid.high (.all Rigid.unary (.arr
  (.app (.var 1) (.var 0)) (.app (.var 1) (.var 0))))

private theorem openInput_kind : HasKind [] openInput .star :=
  .all (.all (.arr (.app (.var rfl) (.var rfl)) (.app (.var rfl) (.var rfl))))

private theorem openInput_normal : ConversionNormal.BetaNormal openInput := by
  have leaf : ConversionNormal.BetaNormal (.app (.var 1) (.var 0)) :=
    .app .var .var (by intro k b h; cases h)
  exact .all (.all (.arr leaf leaf))

theorem open_input_deferred : (recover [] openInput_kind).isNone = true := by
  have exactNF := normal_eq openInput_kind openInput_normal .refl
  calc
    _ = (describe [] (ConversionKeys.key openInput_kind).val).isNone := by simp [recover]; rfl
    _ = (describe [] openInput).isNone := congrArg (fun nf => (describe [] nf).isNone) exactNF
    _ = true := rfl

theorem open_input_inhabited :
    HasType [] [] Term.identity openInput ∧ F1.Typable Term.identity := by
  have leaf : HasKind [Rigid.unary, Rigid.high] (.app (.var 1) (.var 0)) .star := .app (.var rfl) (.var rfl)
  exact ⟨.gen (.gen (.lam leaf (.var rfl leaf))), ⟨[], [], _, trivial, by simp, F1.polymorphicIdentity⟩⟩

/-- Automatic recovery of every observed output supplies the complete rule,
including a new F₁ typing at the result. -/
theorem automatic_step (h : Deriv (w := w) ctx m (.all b a))
    (hf : HasKind (kinds .source w) f b.kind)
    (ok : ∀ i, (recover w ((b.atColumn i).kinding hf)).isSome = true) :
    ∃ i : Instance w b, synthesize w b hf = some i ∧
      HasType (kinds .source w) (ctx.map (Code.realize .source)) m
        ((a.substitute (assign i.output)).realize .source) ∧
      F1.HasType (kinds .target w) (ctx.map (Code.realize .target)) m
        ((a.substitute (assign i.output)).realize .target) := by
  have all := (synthesize_iff w b hf).mpr ok
  cases eq : synthesize w b hf with
  | none => simp [eq] at all
  | some i => exact ⟨i, rfl, (h.inst i).both⟩

open ProducersExamples in
theorem synthesizes_nested_instance :
    (synthesize [] atIdentity (nestedInstance (w := [])).kind).isSome = true := by
  apply (synthesize_iff _ _ _).mpr
  intro i
  change (recover [] Representability.component_kind).isSome = true
  have ok := congrArg Option.isSome recovers_nested_output
  simpa only [Option.isSome_map, Option.isSome_some] using ok

open ProducersExamples in
#guard (synthesize [] atIdentity (nestedInstance (w := [])).kind).isSome

end FrontierResearch.Lowering.ProducersReadback
