import FrontierResearch.Lowering.MonomorphicObservation
import FrontierResearch.Lowering.Representability

/-! Every closed monomorphic unary constructor collapses to the identity
when type arrows are replaced throughout by one of their two operands.
Consequently even an unrestricted observer cannot assign unrelated atomic
outputs to two such inputs. This is a constraint on type expressions. -/
namespace FrontierResearch.Lowering.MonomorphicObserver

open Problem5 Problem5.Omega ConversionCore ConversionNormal MonomorphicObservation

inductive Side where | domain | codomain

def erase (s : Side) : Ty → Ty
  | .var i => .var i
  | .arr a b => match s with | .domain => erase s a | .codomain => erase s b
  | .all k b => .all k (erase s b)
  | .abs k b => .abs k (erase s b)
  | .app f a => .app (erase s f) (erase s a)

private theorem erase_rename (s : Side) (t : Ty) (r : Nat → Nat) :
    erase s (t.rename r) = (erase s t).rename r := by
  induction t generalizing r with
  | var => rfl
  | arr _ _ l h => cases s <;> first | apply l | apply h
  | all _ _ ih | abs _ _ ih => simp only [Ty.rename, erase, ih]
  | app _ _ f a => simp only [Ty.rename, erase, f, a]

private theorem erase_sub (s : Side) (t : Ty) (v : Nat → Ty) :
    erase s (t.subst v) = (erase s t).subst (fun i => erase s (v i)) := by
  have lift (v : Nat → Ty) :
      (fun i => erase s (liftSub v i)) = liftSub (fun i => erase s (v i)) := by
    funext i
    cases i with
    | zero => rfl
    | succ i => exact erase_rename s (v i) Nat.succ
  induction t generalizing v with
  | var => rfl
  | arr _ _ l h => cases s <;> first | apply l | apply h
  | all _ _ ih | abs _ _ ih => simp only [Ty.subst, erase, ih, lift]
  | app _ _ f a => simp only [Ty.subst, erase, f, a]

/-- Erasure respects all raw constructor conversion rules, including β. -/
theorem erase_conv (s : Side) (h : Conv a b) : Conv (erase s a) (erase s b) := by
  induction h with
  | refl => exact .refl
  | sym _ ih => exact ih.sym
  | trans _ _ l r => exact l.trans r
  | arr _ _ l r => cases s <;> first | exact l | exact r
  | all _ ih => exact .all ih
  | abs _ ih => exact .abs ih
  | app _ _ f a => exact .app f a
  | @beta k b a =>
    change Conv (.app (.abs k (erase s b)) (erase s a)) (erase s (instantiate b a))
    have eq : erase s (instantiate b a) = instantiate (erase s b) (erase s a) := by
      unfold instantiate
      rw [erase_sub]
      apply congrArg (fun v => (erase s b).subst v)
      funext i
      cases i <;> rfl
    exact eq ▸ Conv.beta

private theorem erase_tree (s : Side) (h : ArrowTree t) : erase s t = .var 0 := by
  induction h with
  | var => rfl
  | arr _ _ l r => cases s <;> first | exact l | exact r

theorem erase_unary (s : Side) (hg : HasKind [] g Finite.unaryKind) (fg : ForallFree g) :
    Conv (erase s g) identityConstructor := by
  obtain ⟨t, tree, _, cv⟩ := forallFree_closed_arrow hg fg
  have c := erase_conv s cv
  change Conv _ (.abs .star (erase s t)) at c
  rw [erase_tree s tree] at c
  exact c

/-- All outputs of a fixed observer on closed monomorphic unary inputs
agree after erasure, including arbitrary β-convertible output presentations.
The observer can contain higher-order constructors and open variables. -/
theorem compatible (s : Side) (hg : HasKind [] g Finite.unaryKind) (fg : ForallFree g)
    (hj : HasKind [] j Finite.unaryKind) (fj : ForallFree j)
    (left : Conv (.app h g) a) (right : Conv (.app h j) b) :
    Conv (erase s a) (erase s b) :=
  (erase_conv s left).sym.trans ((Conv.app (Conv.refl (a := erase s h))
    ((erase_unary s hg fg).trans (erase_unary s hj fj).sym)).trans (erase_conv s right))

private theorem normal_eq (ha : BetaNormal a) (hb : BetaNormal b) (h : Conv a b) : a = b := by
  obtain ⟨z, left, right⟩ := convJoin h
  exact (normalStarEq ha left).symm.trans (normalStarEq hb right)

/-- A well-kinded observer can return two prescribed free proper variables
at these inputs exactly when the two variable indices agree. -/
theorem variables_iff (hg : HasKind [] g Finite.unaryKind) (fg : ForallFree g)
    (hj : HasKind [] j Finite.unaryKind) (fj : ForallFree j)
    (hi : d[i]? = some Kind.star) (hk : d[k]? = some Kind.star) :
    (∃ h, HasKind d h Finite.highKind ∧ Conv (.app h g) (.var i) ∧ Conv (.app h j) (.var k)) ↔ i = k := by
  constructor
  · rintro ⟨h, _, l, r⟩
    exact Ty.var.inj (normal_eq .var .var (compatible .domain hg fg hj fj l r))
  · rintro rfl
    exact ⟨.abs Finite.unaryKind (.var (i+1)), .abs (.var (i := i+1) hi), .beta, .beta⟩

/-- The demand can even consist of two separately inhabited closed types.
One has one leading universal, the other has two. -/
theorem closed_demand :
    let u := Rigid.unitTy
    let v := Ty.all .star u
    F1.HasType [] [] Term.identity u ∧ F1.HasType [] [] Term.identity v ∧
      ¬ ∃ h, Conv (.app h identityConstructor) u ∧ Conv (.app h doubleArrowConstructor) v := by
  dsimp only
  have ident {d : List Kind} : F1.HasType d [] Term.identity Rigid.unitTy :=
    .gen (.lam (.var rfl) (.var rfl (.var rfl)))
  refine ⟨ident, .gen ident, ?_⟩
  rintro ⟨h, l, r⟩
  have cv := compatible .domain (g := identityConstructor) (.abs (.var rfl)) (by exact trivial)
    (j := doubleArrowConstructor) (.abs (.arr (.var rfl) (.var rfl))) (by exact ⟨trivial,trivial⟩) l r
  have bad := normal_eq (BetaNormal.all .var) (BetaNormal.all (.all .var)) cv
  cases bad

end FrontierResearch.Lowering.MonomorphicObserver
