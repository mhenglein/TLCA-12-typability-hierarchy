import FrontierResearch.Lowering.MonomorphicExpansion
import FrontierResearch.Lowering.MonomorphicPoint

/-! A higher-order observer which uses its argument distinguishes every pair
of distinct closed monomorphic unary constructors. -/
namespace FrontierResearch.Lowering.MonomorphicRigidity
open Problem5 Problem5.Omega MonomorphicObservation MonomorphicExpansion MonomorphicPoint

/-- The size of the normal output depends only on the number of leaves
in the input tree. Each application of the tree copies its argument once per leaf. -/
private def weight (n count : Nat) : Ty → Nat
  | .var i => if i = n then 2 * count + 1 else 2
  | .arr a b => weight n count a + weight n count b
  | .all _ b | .abs _ b => weight (n+1) count b + 1
  | .app f x => if f = .var n then count * weight n count x else weight n count f + weight n count x

private theorem mass_tree (ht : ArrowTree t) : mass t = 2 * leaves t := by
  induction ht with
  | var => rfl
  | arr ha hb l r => simp only [mass,leaves,l,r,Nat.mul_add]

private theorem expansion_mass (ht : ArrowTree t) (p : Ty) (n : Nat) :
    mass (expand n t p) = weight n (leaves t) p := by
  induction p generalizing n with
  | var i =>
    by_cases hit : i = n
    · subst i
      simp [expand_here ht,weight,mass,mass_tree ht]
    · obtain ⟨j,h⟩ := expand_away hit
      simp only [h,weight,if_neg hit,mass]
  | arr a b l r => simp only [expand,weight,mass,l,r]
  | all k b ih | abs k b ih => simp only [expand,weight,mass,ih]
  | app f x l r =>
    by_cases hit : f = .var n
    · simp only [expand,weight,if_pos hit]
      exact (mass_fillAt ht).trans (congrArg (leaves t * ·) (r n))
    · simp only [expand,weight,if_neg hit,mass,l,r]

private theorem weight_pos (p : Ty) (n : Nat) (positive : 0 < count) : 0 < weight n count p := by
  induction p generalizing n with
  | var i => simp only [weight]; split <;> omega
  | arr a b l r => exact Nat.add_pos_left (l n) _
  | all k b ih | abs k b ih => exact Nat.succ_pos _
  | app f x l r =>
    simp only [weight]
    split
    · exact Nat.mul_pos positive (r n)
    · exact Nat.add_pos_left (l n) _

private def Grows (used : Bool) (a b : Nat) : Prop := a ≤ b ∧ (used = true → a < b)

private theorem grows_add (left : Grows x a b) (right : Grows y c d) :
    Grows (x || y) (a+c) (b+d) := by
  obtain ⟨l,sl⟩ := left
  obtain ⟨r,sr⟩ := right
  refine ⟨by omega,?_⟩
  intro either
  rcases Bool.or_eq_true_iff.mp either with hx | hy
  · have := sl hx
    omega
  · have := sr hy
    omega

private theorem growth (p : Ty) (n : Nat) (positive : 0 < a) (more : a < b) :
    Grows (uses n p) (weight n a p) (weight n b p) := by
  induction p generalizing n with
  | var i =>
    by_cases same : i = n
    · subst i
      simp [uses,weight,Grows]
      omega
    · simp [uses,weight,Grows,same]
  | arr a b l r => exact grows_add (l n) (r n)
  | abs k p ih | all k p ih =>
    obtain ⟨weak,strict⟩ := ih (n+1)
    exact ⟨Nat.succ_le_succ weak,fun used => Nat.succ_lt_succ (strict used)⟩
  | app f x l r =>
    by_cases hit : f = .var n
    · have bigger := Nat.lt_trans positive more
      have strict : a * weight n a x < b * weight n b x :=
        Nat.lt_of_le_of_lt (Nat.mul_le_mul_left a (r n).1)
          (Nat.mul_lt_mul_of_pos_right more (weight_pos x n bigger))
      simp only [weight,if_pos hit]
      exact ⟨Nat.le_of_lt strict,fun _ => strict⟩
    · simp only [weight,if_neg hit,uses]
      exact grows_add (l n) (r n)

private theorem same_leaves (ht : ArrowTree t) (hs : ArrowTree s) (p : Ty) (n : Nat)
    (used : uses n p = true) (same : expand n t p = expand n s p) : leaves t = leaves s := by
  have equal := congrArg mass same
  rw [expansion_mass ht,expansion_mass hs] at equal
  rcases Nat.lt_trichotomy (leaves t) (leaves s) with lt | equ | gt
  · exact ((Nat.ne_of_lt ((growth p n (leaves_pos ht) lt).2 used)) equal).elim
  · exact equ
  · exact ((Nat.ne_of_lt ((growth p n (leaves_pos hs) gt).2 used)) equal.symm).elim

private theorem recover (ht : ArrowTree t) (hs : ArrowTree s) (leavesEq : leaves t = leaves s)
    (p : Ty) (n : Nat) (used : uses n p = true) (same : expand n t p = expand n s p) : t = s := by
  induction p generalizing n with
  | var i =>
    have hit : i = n := by simpa [uses] using used
    subst i
    rw [expand_here ht,expand_here hs] at same
    exact (Ty.abs.inj same).2
  | arr a b l r =>
    obtain ⟨left,right⟩ := Ty.arr.inj same
    rcases Bool.or_eq_true_iff.mp used with h | h
    · exact l n h left
    · exact r n h right
  | all k b ih => exact ih (n+1) used (Ty.all.inj same).2
  | abs k b ih => exact ih (n+1) used (Ty.abs.inj same).2
  | app f x l r =>
    by_cases hit : f = .var n
    · simp only [expand,if_pos hit] at same
      have argMass : mass (expand n t x) = mass (expand n s x) := by
        rw [expansion_mass ht,expansion_mass hs,leavesEq]
      exact MonomorphicPoint.fillAt_equal_mass ht hs argMass same
    · simp only [expand,if_neg hit] at same
      obtain ⟨left,right⟩ := Ty.app.inj same
      rcases Bool.or_eq_true_iff.mp used with h | h
      · exact l n h left
      · exact r n h right

/-- Either H is pointwise constant on arbitrary arguments or H is injective
on the closed unary constructors whose normal form is a monomorphic arrow tree. -/
theorem constant_or_injective (hh : HasKind ctx h Rigid.high) :
    (∀ x y, Conv (.app h x) (.app h y)) ∨
    (∀ {f g}, ClosedArrowConstructor f → ClosedArrowConstructor g →
      (Conv (.app h f) (.app h g) ↔ Conv f g)) := by
  cases present : uses 0 (body hh) with
  | false => exact .inl (constant_of_unused hh present)
  | true =>
    right
    rintro f g ⟨t,ht,_,ft⟩ ⟨s,hs,_,gs⟩
    refine ⟨?_,fun eq => .app .refl eq⟩
    intro eq
    have same := ObserverPairs.same_normal (observed_normal hh ht) (observed_normal hh hs)
      ((observed hh ht ft).sym.trans (eq.trans (observed hh hs gs)))
    have counts := same_leaves ht hs _ 0 present same
    exact ft.trans ((Conv.abs (recover ht hs counts _ 0 present same ▸ Conv.refl)).trans gs.sym)

/-- One collision between distinct closed, syntactically forall-free unary
constructors forces agreement on every subsequent pair of constructor arguments. -/
theorem collision_forces_constant (hh : HasKind ctx h Rigid.high)
    (kf : HasKind [] f Rigid.unary) (kg : HasKind [] g Rigid.unary)
    (ff : ForallFree f) (fg : ForallFree g) (distinct : ¬ Conv f g)
    (collision : Conv (.app h f) (.app h g)) (x y : Ty) : Conv (.app h x) (.app h y) := by
  rcases constant_or_injective hh with same | inj
  · exact same x y
  · exact (distinct ((inj (forallFree_closed_arrow kf ff) (forallFree_closed_arrow kg fg)).mp collision)).elim

end FrontierResearch.Lowering.MonomorphicRigidity
