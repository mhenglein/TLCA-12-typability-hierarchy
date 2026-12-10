import FrontierResearch.Lowering.StateTransition
import FrontierResearch.Lowering.LocalSubstitution
import FrontierResearch.Lowering.UnaryProbe
import FrontierResearch.Lowering.ObserverPairs

/-! A unary constructor cannot identify one pair of different proper inputs
while distinguishing another pair. The ambient kind context is unrestricted. -/
namespace FrontierResearch.Lowering.UnaryRigidity

open Problem5 Problem5.Omega FiniteClients ConversionNormal ConversionKeys

private theorem lift_eq_test {s r p q : Nat → Ty}
    (keep : ∀ i, s i = r i → p i = q i) (i : Nat)
    (eq : liftSub s i = liftSub r i) : liftSub p i = liftSub q i := by
  cases i with
  | zero => rfl
  | succ j =>
    have same := congrArg (fun z : Ty => z.subst (oneSub Rigid.unitTy)) eq
    change ((s j).rename Nat.succ).subst (oneSub Rigid.unitTy) =
      ((r j).rename Nat.succ).subst (oneSub Rigid.unitTy) at same
    rw [StateTransition.drop_rename, StateTransition.drop_rename] at same
    exact congrArg (Ty.rename Nat.succ) (keep j same)

/-- Equality of two raw instances is decided at the variable positions of
the original tree. The second pair of substitutions can preserve all those
equalities without making the substitutions equal at unused positions. -/
private theorem transfer (body : Ty) {s r p q : Nat → Ty}
    (keep : ∀ i, s i = r i → p i = q i)
    (eq : body.subst s = body.subst r) : body.subst p = body.subst q := by
  induction body generalizing s r p q with
  | var i => exact keep i eq
  | arr a b ia ib =>
    obtain ⟨l,r⟩ := Ty.arr.inj eq
    simp only [Ty.subst, ia keep l, ib keep r]
  | app a b ia ib =>
    obtain ⟨l,r⟩ := Ty.app.inj eq
    simp only [Ty.subst, ia keep l, ib keep r]
  | abs k b ih => exact congrArg (Ty.abs k) (ih (lift_eq_test keep) (Ty.abs.inj eq).2)
  | all k b ih => exact congrArg (Ty.all k) (ih (lift_eq_test keep) (Ty.all.inj eq).2)

private theorem probe_at (g x : Ty) : instantiate (UnaryProbe.probe g) x = .app g x := by
  change Ty.app ((g.rename Nat.succ).subst (oneSub x)) x = .app g x
  rw [StateTransition.drop_rename]

/-- A single collision of distinct proper inputs forces G to give the same
output on every input. No closedness assumption on G or its inputs is needed. -/
theorem collision_forces_constant (kg : HasKind d g Rigid.unary)
    (ka : HasKind d a .star) (kb : HasKind d b .star)
    (distinct : ¬ Conv a b) (collision : Conv (.app g a) (.app g b)) (x y : Ty) :
    Conv (.app g x) (.app g y) := by
  let hp := UnaryProbe.probe_kind kg
  let body := (key hp).val
  let na := (key ka).val
  let nb := (key kb).val
  have apart : na ≠ nb := by
    intro eq
    have mid : Conv na nb := by rw [eq]; exact .refl
    exact distinct ((key ka).property.2.trans (mid.trans (key kb).property.2.sym))
  have eval {z w} (eq : Conv z w) : Conv (.app g z) (instantiate body w) := by
    rw [← probe_at g z]
    exact LocalKinding.inst_congr (key hp).property.2 eq
  have col : Conv (instantiate body na) (instantiate body nb) :=
    (eval (key ka).property.2).sym.trans (collision.trans (eval (key kb).property.2))
  have same := ObserverPairs.same_normal
    (LocalSubstitution.proper_inst_normal (LocalKinding.key_kind hp) (key hp).property.1 (key ka).property.1)
    (LocalSubstitution.proper_inst_normal (LocalKinding.key_kind hp) (key hp).property.1 (key kb).property.1) col
  have every : instantiate body x = instantiate body y := by
    apply transfer body (s := oneSub na) (r := oneSub nb) (p := oneSub x) (q := oneSub y) _ same
    intro i eq
    cases i with
    | zero => exact (apart eq).elim
    | succ => rfl
  have left := eval (Conv.refl (a := x))
  rw [every] at left
  exact left.trans (eval (Conv.refl (a := y))).sym

/-- One pair of distinguishable outputs certifies injectivity on all
well-kinded proper inputs in the same context. -/
theorem nonconstant_iff_inputs (kg : HasKind d g Rigid.unary)
    (diff : ¬ Conv (.app g x) (.app g y))
    (ka : HasKind d a .star) (kb : HasKind d b .star) :
    Conv (.app g a) (.app g b) ↔ Conv a b := by
  constructor
  · intro col
    apply Classical.byContradiction
    intro apart
    exact diff (collision_forces_constant kg ka kb apart col x y)
  · intro equal
    exact .app .refl equal

/-- For an operator on constructors, application at U merges identity and
constant U while separating identity from duplication. Constant U uses a
universal, so this control leaves the wholly monomorphic input case open. -/
theorem order_two_control :
    ∃ h i c dup, HasKind [] h Rigid.high ∧ HasKind [] i Rigid.unary ∧
      HasKind [] c Rigid.unary ∧ HasKind [] dup Rigid.unary ∧ ¬ Conv i c ∧
      Conv (.app h i) (.app h c) ∧ ¬ Conv (.app h i) (.app h dup) := by
  let U := Rigid.unitTy
  let i := Ty.abs .star (.var 0)
  let c := Ty.abs .star U
  let dup := Ty.abs .star (.arr (.var 0) (.var 0))
  let h := Ty.abs Rigid.unary (.app (.var 0) U)
  have ku {d : List Kind} : HasKind d U .star := .all (.arr (.var rfl) (.var rfl))
  have hi : Conv (.app h i) U := (Conv.beta).trans .beta
  have hc : Conv (.app h c) U := (Conv.beta).trans .beta
  have hd : Conv (.app h dup) (.arr U U) := (Conv.beta).trans .beta
  refine ⟨h,i,c,dup,.abs (.app (.var rfl) ku),.abs (.var rfl),.abs ku,
    .abs (.arr (.var rfl) (.var rfl)),?_,hi.trans hc.sym,?_⟩
  · intro eq
    have raw := ObserverPairs.same_normal (a := i) (.abs .var)
      (b := c) (.abs (.all (.arr .var .var))) eq
    exact (by decide : i ≠ c) raw
  · intro eq
    exact UnaryProbe.arrow_ne_all (hd.sym.trans (eq.sym.trans hi))

end FrontierResearch.Lowering.UnaryRigidity
