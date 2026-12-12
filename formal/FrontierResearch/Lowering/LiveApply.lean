import FrontierResearch.Lowering.LiveShare

/-! Turn f u into the self-application of L = λx.x (λr b c.c u) f.
The selector throws away two copies. Neither change of subject here
is a typing rule. We prove explicit transformations of derivations. -/
namespace FrontierResearch.Lowering.LiveApply
open Problem5 Problem5.Omega Subject SingleRedex FixedOperator

private abbrev up := Subject.rename Nat.succ

def useArg (u : Term) := Term.lam (.app (.var 0) (up u))
def ignoreOne (u : Term) := Term.lam (useArg (up u))
def selectArg (u : Term) := Term.lam (ignoreOne (up u))
def body (f u : Term) := Term.app (.app (.var 0) (selectArg (up u))) (up f)
def value (f u : Term) := Term.lam (body f u)
def copies (f u : Term) := Term.app (value f u) (value f u)
def shared (f u : Term) := Term.app Term.selfApp (value f u)
def shell := Term.lam (.lam (shared (.var 1) (.var 0)))

private theorem move (s : Nat → Term) (u : Term) : subst (lift s) (up u) = up (subst s u) := by
  rw [up,TermCandidates.subst_rename,TermCandidates.rename_subst]
  rfl

private theorem use_sub (s : Nat → Term) (u : Term) :
    subst s (useArg u) = useArg (subst s u) := by
  simp only [useArg,subst,move]
  rfl

private theorem ignore_sub (s : Nat → Term) (u : Term) :
    subst s (ignoreOne u) = ignoreOne (subst s u) := by
  simp only [ignoreOne,subst,use_sub,move]

private theorem select_sub (s : Nat → Term) (u : Term) :
    subst s (selectArg u) = selectArg (subst s u) := by
  simp only [selectArg,subst,ignore_sub,move]

private theorem share_sub (s : Nat → Term) (f u : Term) :
    subst s (shared f u) = shared (subst s f) (subst s u) := by
  simp only [shared,value,body,subst,select_sub,move]
  rfl

private theorem pop (u a : Term) : subst (one a) (up u) = u := SpliceOmega.inst_rename _ _

private theorem open_body (f u a : Term) :
    inst (body f u) a = .app (.app a (selectArg u)) f := by
  simp only [body,inst,subst,select_sub,pop]
  rfl

/-- Only the two outer applications of the closed combinator reduce. -/
theorem pack (f u : Term) : Steps (.app (.app shell f) u) (shared f u) := by
  have a : inst (.lam (shared (.var 1) (.var 0))) f = .lam (shared (up f) (.var 0)) := by
    simp only [inst,subst,share_sub]
    rfl
  have b : inst (shared (up f) (.var 0)) u = shared f u := by
    simp only [inst,share_sub,pop]
    rfl
  apply Steps.cons (.left (.beta _ _))
  rw [a]
  apply Steps.cons (.beta _ _)
  rw [b]; exact .refl _

theorem duplicate (f u : Term) : Step (shared f u) (copies f u) := .beta _ _

/-- L L → L A f → A A f f → (λb c.c u) f f → (λc.c u) f → f u. -/
theorem expose (f u : Term) : Steps (copies f u) (.app f u) := by
  apply Steps.cons (.beta _ _)
  rw [open_body]
  apply Steps.cons (.left (.beta _ _))
  rw [open_body]
  apply Steps.cons (.left (.left (.beta _ _)))
  have oneLess : inst (ignoreOne (up u)) (selectArg u) = ignoreOne u := by
    rw [inst,ignore_sub,pop]
  rw [oneLess]
  apply Steps.cons (.left (.beta _ _))
  have last : inst (useArg (up u)) f = useArg u := by rw [inst,use_sub,pop]
  rw [last]
  apply Steps.cons (.beta _ _)
  change Steps (.app f (subst (one f) (up u))) _
  rw [pop]
  exact .refl _

/-- P(X) = X → D → D → C. -/
def chooser (x d c : Ty) := Ty.arr x (.arr d (.arr d c))

private abbrev fixedD := Ty.arr (.var 1) (.var 0)
private abbrev highD := Ty.arr (.var 3) (.var 2)
private abbrev inside := Ty.arr (chooser (.var 1) highD (.var 2)) (.arr highD (.var 0))

/-- Under C and B, give L the declaration ∀X Y.(P(X) → D → Y) → Y. -/
def scheme := Ty.all .star (.all .star (.arr inside (.var 0)))

def arrowType := Ty.all .star (.all .star (.arr fixedD fixedD))

private theorem kc : F1.HasKind (.star :: .star :: ks) (.var 0) .star := .var rfl
private theorem kd : F1.HasKind (.star :: .star :: ks) fixedD .star :=
  .arr (.var rfl) (.var rfl)

private theorem supply :
    F1.HasType (.star :: .star :: ks) (.var 1 :: fixedD :: g)
      (value (.var 1) (.var 0)) scheme := by
  have kD : F1.HasKind (.star :: .star :: .star :: .star :: ks) highD .star :=
    .arr (.var rfl) (.var rfl)
  have kA := F1.HasKind.arr (F1.HasKind.var (i := 1) (k := .star) (d := .star :: .star :: .star :: .star :: ks) rfl)
    (.arr kD (.arr kD (.var (i := 2) rfl)))
  have kH : F1.HasKind (.star :: .star :: .star :: .star :: ks) inside .star :=
    .arr kA (.arr kD (.var rfl))
  apply F1.HasType.gen
  apply F1.HasType.gen
  apply F1.HasType.lam kH
  apply F1.HasType.app _ (.var (i := 2) rfl kD)
  apply F1.HasType.app (.var (i := 0) rfl kH)
  exact .lam (.var rfl) (.lam kD (.lam kD
    (.app (.var rfl kD) (.var (i := 4) rfl (.var (i := 3) rfl)))))

private theorem use_twice (fn : F1.HasType (.star :: .star :: ks) g x scheme) :
    F1.HasType (.star :: .star :: ks) g (.app x x) (.var 0) := by
  have h := kc (ks := ks)
  have d := kd (ks := ks)
  have kA : F1.HasKind (.star :: .star :: ks) (chooser (.var 0) fixedD (.var 0)) .star :=
    .arr h (.arr d (.arr d h))
  have outside := F1.HasType.inst (.inst fn kA) h
  have insideUse := F1.HasType.inst (.inst fn h) (.arr d h)
  exact .app outside insideUse

/-- A System F derivation suffices for the combinator itself. The
two type variables index the input and output of the supplied call. -/
theorem shell_first : F1.HasType d g shell arrowType := by
  apply F1.HasType.gen
  apply F1.HasType.gen
  apply F1.HasType.lam kd
  apply F1.HasType.lam (.var rfl)
  apply F1.HasType.app _ supply
  have k := F1.Boundary.typing_is_proper (supply (ks := d) (g := []))
  exact .lam k (use_twice (.var rfl k))

private theorem apply_type (a b : Ty) :
    instantiate (.arr (.arr (a.rename Nat.succ) (.var 0)) (.arr (a.rename Nat.succ) (.var 0))) b =
      .arr (.arr a b) (.arr a b) := by
  have eq : instantiate (a.rename Nat.succ) b = a := by
    unfold instantiate
    rw [ConversionCore.tySR]
    exact ConversionCore.tyIdentity a
  change Ty.arr (.arr (instantiate (a.rename Nat.succ) b) b)
    (.arr (instantiate (a.rename Nat.succ) b) b) = _
  rw [eq]

private theorem first_shell (h : F1.HasType d g m t) (eq : m = .app f u) :
    F1.HasType d g (.app (.app shell f) u) t := by
  induction h with
  | var | lam => cases eq
  | @app d g op a b arg hf hu _ _ =>
    cases eq
    cases F1.Boundary.typing_is_proper hf with
    | arr ka kb =>
      have h := F1.HasType.inst (.inst (shell_first (g := g)) ka) kb
      have h := (congrArg (F1.HasType d g shell) (apply_type a b)).mp h
      exact .app (.app h hf) hu
  | gen _ ih => exact .gen (ih eq)
  | inst _ k ih => exact .inst (ih eq) k
  | conv _ cv k ih => exact .conv (ih eq) cv k

private theorem omega_shell (h : HasType d g m t) (eq : m = .app f u) :
    HasType d g (.app (.app shell f) u) t := by
  induction h with
  | var | lam => cases eq
  | @app d g op a b arg hf hu _ _ =>
    cases eq
    cases LocalKinding.proper hf with
    | arr ka kb =>
      have h := HasType.inst (.inst (F1.Embedding.hasType_embed (shell_first (g := g))) ka) kb
      have h := (congrArg (HasType d g shell) (apply_type a b)).mp h
      exact .app (.app h hf) hu
  | gen _ ih => exact .gen (ih eq)
  | inst _ k ih => exact .inst (ih eq) k
  | conv _ cv k ih => exact .conv (ih eq) cv k

theorem first (wf : SubjectPreservation.WellFormed d g) :
    (F1.HasType d g (shared f u) t ↔ F1.HasType d g (.app f u) t) ∧
    (F1.HasType d g (copies f u) t ↔ F1.HasType d g (.app f u) t) := by
  have toShared := fun h : F1.HasType d g (.app f u) t =>
    SubjectPreservation.typing_steps (first_shell h rfl) wf (pack f u)
  have copy := fun h : F1.HasType d g (shared f u) t =>
    SubjectPreservation.typing_step h wf (duplicate f u)
  have out := fun h : F1.HasType d g (copies f u) t =>
    SubjectPreservation.typing_steps h wf (expose f u)
  exact ⟨⟨fun h => out (copy h),toShared⟩,⟨out,fun h => copy (toShared h)⟩⟩

theorem omega (wf : ∀ r ∈ g, HasKind d r .star) :
    (HasType d g (shared f u) t ↔ HasType d g (.app f u) t) ∧
    (HasType d g (copies f u) t ↔ HasType d g (.app f u) t) := by
  have toShared := fun h : HasType d g (.app f u) t =>
    SpliceOmega.typing_steps (omega_shell h rfl) wf (pack f u)
  have copy := fun h : HasType d g (shared f u) t =>
    SpliceOmega.typing_steps h wf (.cons (duplicate f u) (.refl _))
  have out := fun h : HasType d g (copies f u) t =>
    SpliceOmega.typing_steps h wf (expose f u)
  exact ⟨⟨fun h => out (copy h),toShared⟩,⟨out,fun h => copy (toShared h)⟩⟩

theorem low :
    (F1.Typable (shared f u) ↔ F1.Typable (.app f u)) ∧
    (F1.Typable (copies f u) ↔ F1.Typable (.app f u)) := by
  constructor <;> constructor <;> rintro ⟨d,g,t,scope,wf,h⟩ <;> refine ⟨d,g,t,scope,wf,?_⟩
  · exact (first wf).1.mp h
  · exact (first wf).1.mpr h
  · exact (first wf).2.mp h
  · exact (first wf).2.mpr h

end FrontierResearch.Lowering.LiveApply
