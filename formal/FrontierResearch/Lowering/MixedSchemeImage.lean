import FrontierResearch.Lowering.MixedSchemeTransport

/-! Recognize the simultaneous interpretation A := H I, S X := H (λZ.X).
Testing H on a fresh proper variable V marks the fixed call by S V. -/
namespace FrontierResearch.Lowering.MixedSchemeImage
open Problem5 Problem5.Omega ConversionCore ConversionNormal MixedSchemeTransport

/-- The context keeps its length. The old A position now names the fresh V. -/
private def mark (depth i : Nat) : Ty :=
  if i = depth + 1 then .app (.var depth) (.var (depth + 1)) else .var i

private theorem lift_mark (d : Nat) : liftSub (mark d) = mark (d+1) := by
  funext i
  cases i with
  | zero => rfl
  | succ i =>
    by_cases h : i = d+1
    · subst i; simp [mark,liftSub,Ty.rename]
    · simp [mark,liftSub,Ty.rename,h]

private def unmark (d : Nat) : Ty → Ty
  | .var i => .var i
  | .arr a b => .arr (unmark d a) (unmark d b)
  | .all q b => .all q (unmark (d+1) b)
  | .abs q b => .abs q (unmark (d+1) b)
  | .app f x =>
    if f = .var d ∧ x = .var (d+1) then .var (d+1)
    else .app (unmark d f) (unmark d x)

private theorem no_bare_marker (x : Ty) (d : Nat) : x.subst (mark d) ≠ .var (d+1) := by
  cases x with
  | var i => by_cases h : i = d+1 <;> simp [Ty.subst,mark,h]
  | arr | all | abs | app => simp [Ty.subst]

private theorem unmark_mark (b : Ty) (d : Nat) : unmark d (b.subst (mark d)) = b := by
  induction b generalizing d with
  | var i => by_cases h : i = d+1 <;> simp [Ty.subst,mark,h,unmark]
  | arr _ _ ih il => simp only [Ty.subst,unmark,ih,il]
  | all _ _ ih | abs _ _ ih => simp only [Ty.subst,unmark,lift_mark,ih]
  | app f x ih il => simp [Ty.subst,unmark,no_bare_marker x d,ih,il]

private theorem normal_mark (hk : HasKind ctx b k) (hn : BetaNormal b) :
    BetaNormal (b.subst (mark d)) := by
  apply LocalSubstitution.normal_sub hn hk
  intro i j _
  by_cases h : i = d+1
  · simp only [mark,h,if_true]
    exact ⟨.app .var .var (fun _ _ bad => by cases bad), fun _ _ _ bad => by cases bad⟩
  · simp only [mark,h,if_false]
    exact ⟨.var,fun _ _ _ bad => by cases bad⟩

/-- Read H(F) as S(F V), keeping every outer variable in scope. -/
private def probe : Nat → Ty
  | 0 => .abs Rigid.unary (.app (.var 1) (.app (.var 0) (.var 2)))
  | i+1 => .var (i+2)

private theorem probe_valid (tail : List Kind) :
    LocalSubstitution.Valid (Rigid.high :: tail) (Rigid.unary :: .star :: tail) probe := by
  intro i j look
  cases i with
  | zero => cases look; exact .abs (.app (.var rfl) (.app (.var rfl) (.var rfl)))
  | succ i => exact .var (i := i+2) look

private theorem lift_apply (t : Ty) (s : Nat → Ty) :
    (t.rename Nat.succ).subst (liftSub s) = (t.subst s).rename Nat.succ := by
  rw [tySR,tyRS]; rfl

private theorem lift_valid (v : LocalSubstitution.Valid d e s) (pre : List Kind) :
    LocalSubstitution.Valid (pre ++ d) (pre ++ e) (FiniteClients.liftSubN pre.length s) := by
  induction pre with
  | nil => exact v
  | cons _ _ ih => exact LocalSubstitution.lift_valid ih

private theorem eta_slot (pre tail : List Kind) {i k}
    (hi : (pre ++ Rigid.unary :: .star :: tail)[i]? = some k) (hk : F1.FirstKind k) :
    F1.HasKind (pre ++ Rigid.unary :: .star :: tail)
      (FiniteClients.liftSubN pre.length ProperEta.etaSub i) k := by
  induction pre generalizing i with
  | nil =>
    cases i with
    | zero => cases hi; exact .abs (.app (.var rfl) (.var rfl))
    | succ i => exact .var (i := i+1) hi
  | cons q pre ih =>
    cases i with
    | zero => exact .var hi
    | succ i => exact F1.Boundary.kind_rename (ih hi) (fun {_ _} h => h)

private abbrev lifted := FiniteClients.liftSubN

private theorem measured_var (d i : Nat) :
    Conv ((lifted d interpret i).subst (lifted d probe)) ((lifted d ProperEta.etaSub i).subst (mark d)) := by
  induction d generalizing i with
  | zero =>
    cases i with
    | zero => exact ConversionKeys.passes_conv 3 _
    | succ i => cases i with
                | zero => exact ConversionKeys.passes_conv 2 _
                | succ i => exact .refl
  | succ d ih =>
    rw [← lift_mark]
    cases i with
    | zero => exact .refl
    | succ i =>
      change Conv ((lifted d interpret i).rename Nat.succ |>.subst (liftSub (lifted d probe)))
        ((lifted d ProperEta.etaSub i).rename Nat.succ |>.subst (liftSub (mark d)))
      rw [lift_apply,lift_apply]
      exact convRename (ih i) _

private theorem eta_interpret (d i : Nat) :
    Conv ((lifted d ProperEta.etaSub i).subst (lifted d interpret)) (lifted d interpret i) := by
  induction d generalizing i with
  | zero =>
    cases i with
    | zero => exact ConversionKeys.passes_conv 1 _
    | succ i => exact .refl
  | succ d ih =>
    cases i with
    | zero => exact .refl
    | succ i =>
      change Conv ((lifted d ProperEta.etaSub i).rename Nat.succ |>.subst (liftSub (lifted d interpret))) _
      rw [lift_apply]
      exact convRename (ih i) _

/-- Decode a kinded source by normalizing after the fresh probe. The local
prefix may bind its own types and constructors above the shared H. -/
def candidate (pre : List Kind) (ka : HasKind (pre ++ Rigid.high :: tail) a k) : Ty :=
  unmark pre.length (ConversionKeys.key (LocalKinding.kind_subst ka (lift_valid (probe_valid tail) pre))).val

private theorem decode_normal (pre : List Kind)
    (kb : F1.HasKind (pre ++ Rigid.unary :: .star :: tail) b k)
    (ka : HasKind (pre ++ Rigid.high :: tail) a k)
    (shape : Conv (b.subst (lifted pre.length interpret)) a) :
    let e := b.subst (lifted pre.length ProperEta.etaSub)
    F1.HasKind (pre ++ Rigid.unary :: .star :: tail) (candidate pre ka) k ∧
      Conv (candidate pre ka) e := by
  let e := b.subst (lifted pre.length ProperEta.etaSub)
  have ke : F1.HasKind _ e k := F1.Boundary.kind_subst kb (eta_slot pre tail)
  let nk := F1.Embedding.hasKind_embed ke
  let n := ConversionKeys.key nk
  have measure : Conv ((b.subst (lifted pre.length interpret)).subst (lifted pre.length probe))
      (e.subst (mark pre.length)) := by
    unfold e
    rw [tySS,tySS]
    exact ConversionReflection.subst_congr b (measured_var _)
  have cn := (Rigid.raw_sub shape.sym _).trans (measure.trans (Rigid.raw_sub n.property.2 _))
  have recovered : candidate pre ka = n.val := by
    unfold candidate
    rw [LocalKinding.key_of_normal _ (normal_mark (LocalKinding.key_kind nk) n.property.1) cn,unmark_mark]
  rw [recovered]
  exact ⟨(F1.conv_wellKinded (ConversionReflection.key_in_f1 ke)).2,n.property.2.sym⟩

/-- At proper kind, decoding recovers the original interface up to beta. -/
theorem recovers (pre : List Kind)
    (kb : F1.HasKind (pre ++ Rigid.unary :: .star :: tail) b .star)
    (ka : HasKind (pre ++ Rigid.high :: tail) a .star)
    (eq : Conv (b.subst (lifted pre.length interpret)) a) : Conv (candidate pre ka) b :=
  (decode_normal pre kb ka eq).2.trans (ProperEta.under_prefix kb)

/-- The observation map reflects equality at every proper result type, also
below binders. The unary collision in MixedSchemeTransport shows the limit. -/
theorem reflects (pre : List Kind)
    (kx : F1.HasKind (pre ++ Rigid.unary :: .star :: tail) x .star)
    (ky : F1.HasKind (pre ++ Rigid.unary :: .star :: tail) y .star) :
    Conv (x.subst (lifted pre.length interpret)) (y.subst (lifted pre.length interpret)) ↔ Conv x y := by
  constructor
  · intro eq
    have k := LocalKinding.kind_subst (F1.Embedding.hasKind_embed ky) (lift_valid (valid tail) pre)
    exact (recovers pre kx k eq).sym.trans (recovers pre ky k .refl)
  · intro eq
    exact Rigid.raw_sub eq _

/-- Check the candidate's kind and the normal form of its reinterpreted type. -/
def accepts (pre : List Kind) (ka : HasKind (pre ++ Rigid.high :: tail) a k) : Bool :=
  if h : Representability.inferKind (pre ++ Rigid.unary :: .star :: tail) (candidate pre ka) = some k then
    let kr := LocalKinding.kind_subst (F1.Embedding.hasKind_embed (Representability.infer_iff.mp h))
      (lift_valid (valid tail) pre)
    decide ((ConversionKeys.key kr).val = (ConversionKeys.key ka).val)
  else false

/-- A passing test returns this particular well-kinded representative. -/
theorem candidate_correct (pre : List Kind) (ka : HasKind (pre ++ Rigid.high :: tail) a k)
    (ok : accepts pre ka = true) :
    F1.HasKind (pre ++ Rigid.unary :: .star :: tail) (candidate pre ka) k ∧
      Conv ((candidate pre ka).subst (lifted pre.length interpret)) a := by
  unfold accepts at ok
  split at ok
  · rename_i yes
    exact ⟨Representability.infer_iff.mp yes,(ConversionKeys.key_eq_iff _ _).mp (of_decide_eq_true ok)⟩
  · contradiction

/-- Membership in the image is decidable at every kind. At function kind,
two representatives may have the same image, but one representative suffices. -/
theorem accepts_iff (pre : List Kind) (ka : HasKind (pre ++ Rigid.high :: tail) a k) :
    accepts pre ka = true ↔ ∃ b, F1.HasKind (pre ++ Rigid.unary :: .star :: tail) b k ∧
      Conv (b.subst (lifted pre.length interpret)) a := by
  constructor
  · intro ok
    exact ⟨_,candidate_correct pre ka ok⟩
  · rintro ⟨b,kb,eq⟩
    obtain ⟨kc,ce⟩ := decode_normal pre kb ka eq
    unfold accepts
    rw [dif_pos (Representability.infer_iff.mpr kc),decide_eq_true_eq]
    apply (ConversionKeys.key_eq_iff _ _).mpr
    apply (Rigid.raw_sub ce _).trans
    rw [tySS]
    exact (ConversionReflection.subst_congr b (eta_interpret _)).trans eq

end FrontierResearch.Lowering.MixedSchemeImage
