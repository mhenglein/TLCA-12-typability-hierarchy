import TLCA12.ParameterStates

/-! On the orbit starting at zero, each action repeats. A collision
on assignments works uniformly for every proper observation. -/
namespace TLCA12.Offset.Pattern.Parameter.Parity
open FomegaCollapse Spine Scheme SpanTest
variable {K V : List Kind} {s t : KSub K K} {i j : Kind} {n d : Nat}

def ReturnAt (s : KSub K K) (i p : Nat) :=
  ∀ A : Ty K, parity (value (iterate s (i+p) A)) = parity (value (iterate s i A))

theorem collide (xs : List X) (f : Nat → X) (cover : ∀ i, f i ∈ xs) :
    ∃ i j, i < j ∧ j ≤ xs.length ∧ f i = f j := by
  apply Classical.byContradiction
  intro h
  have nd : ((List.range (xs.length+1)).map f).Nodup := by
    apply List.pairwise_map.mpr
    have l : (List.range (xs.length+1)).Pairwise (· < ·) := List.pairwise_lt_range
    apply List.Pairwise.imp_of_mem _ l
    intro i j _ q u e
    exact h ⟨i,j,u,Nat.le_of_lt_succ (List.mem_range.mp q),e⟩
  have a : (List.range (xs.length+1)).map f ⊆ xs := by
    intro x p
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp p
    exact cover i
  have e := nd.length_le_of_subset a
  rw [List.length_map,List.length_range] at e
  omega

theorem period (s : KSub K K) :
    ∃ i p, 0 < p ∧ p ≤ states K ∧ ReturnAt s i p := by
  obtain ⟨xs,r,g⟩ := finite_states K
  obtain ⟨i,j,l,b,e⟩ := collide xs (fun n => orbit s n (nilState K)) (fun _ => g _)
  refine ⟨i,j-i,by omega,by omega,?_⟩
  intro A
  rw [Nat.add_sub_of_le (Nat.le_of_lt l),reads,reads]
  exact congrArg (observe A) e.symm

variable {i p a b : Nat}

theorem ReturnAt.later (e : ReturnAt s i p) (h : i ≤ a) : ReturnAt s a p := by
  intro A
  have u := e (iterate s (a-i) A)
  rwa [iter_add,iter_add,← Nat.add_assoc,Nat.sub_add_cancel h] at u

theorem ReturnAt.multiple (e : ReturnAt s i p) (h : p ∣ a) : ReturnAt s i a := by
  obtain ⟨k,rfl⟩ := h
  induction k with
  | zero => rw [Nat.mul_zero]; exact fun _ => rfl
  | succ k ih =>
    intro A
    rw [Nat.mul_succ,← Nat.add_assoc]
    exact (e.later (Nat.le_add_right i (p*k)) A).trans (ih A)

theorem ReturnAt.row (e : ReturnAt s i p) (h : Commute s t) (A : Ty K) (b : Nat) :
    parity (trace s t A (i+p) b) = parity (trace s t A i b) := by
  unfold trace walk
  rw [← value_conv (commute_iter h A (i+p) b),← value_conv (commute_iter h A i b)]
  exact e _

end TLCA12.Offset.Pattern.Parameter.Parity
