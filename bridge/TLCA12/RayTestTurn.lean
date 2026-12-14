import TLCA12.RayTestComb

/-! Every deterministic choice on the comb is solvable.
A walk following it can turn into at most one tooth. -/
namespace TLCA12.Offset.RayTest
open FomegaCollapse Scheme Network Adapter WalkTest CrossTest PairShape.Probe

variable {X V E : Type} {D : Alphabet X} {G : Diagram V E X}
  {s t : List X} {p : List E} {e : E} {u v : V} {x : X} {i j n : Nat}

namespace Comb

variable (f : Nat → Nat) (A : Alphabet Unit)

private theorem nextTurn (turn : Nat → Prop) :
    ∃ h : Nat → Nat, ∀ n, (turn n → h n = f n+1) ∧ (¬ turn n → h n = h (n+1)) := by
  classical
  let value (P : Nat → Prop) :=
    if a : ∃ k, P k then f (Classical.choose (leastNat a)) + 1 else 0
  let later (n k : Nat) := n ≤ k ∧ turn k
  refine ⟨fun n => value (later n),fun n => ⟨?_,?_⟩⟩
  · intro a
    have y : later n n := ⟨Nat.le_refl _,a⟩
    have ex : ∃ k, later n k := ⟨n,y⟩
    have spec := Classical.choose_spec (leastNat ex)
    have eq := Nat.le_antisymm (spec.2 n y) spec.1.1
    simp only [value,dite_eq_left ex,eq]
  · intro no
    have eq : later n = later (n+1) := by
      funext k
      apply propext
      constructor
      · rintro ⟨le,t⟩
        have ne : k ≠ n := fun eq => no (eq ▸ t)
        exact ⟨by omega,t⟩
      · rintro ⟨le,t⟩
        exact ⟨by omega,t⟩
    exact congrArg value eq

theorem policies : Policies (graph f) () := by
  intro R used det
  obtain ⟨h,b⟩ := nextTurn f (fun n => R (n,0) (.row n (f n)))
  let k : Nat × Nat → Nat
    | (n,0) => h n
    | (_,m+1) => m
  refine ⟨k,?_⟩
  rintro ⟨n,(_|_|m)⟩ e a
  · have mem := used _ _ a
    simp [graph] at mem
    rcases mem with rfl|rfl
    · have eq := (b n).2 (fun t => by cases det _ _ _ a t)
      simp [Cost,graph,k,eq]
    · simp [Cost,graph,k,(b n).1 a]
  · simpa [graph] using used _ _ a
  · obtain rfl : e = Port.row n m := by simpa [graph] using used _ _ a
    simp [Cost,graph,k]

theorem everySelection {R : Nat × Nat → Port → Prop} {U : Nat × Nat → Prop}
    {m : Nat × Nat → Tm} (used : Uses (graph f) R) (det : Single R)
    (a : Acts (graph f) () R U m) :
    AtOrder 0 (graph f).d (fun v => some (m v)) := by
  obtain ⟨k,b⟩ := policies f _ used det
  exact a.ordinary (n := 1) (fun e => by cases e <;> simp [graph])
    ⟨k,fun v _ => b v⟩

theorem gap : FiniteInputs (graph id) ∧ Families A (graph id) ∧
    (∀ x, Policies (graph id) x) ∧ ¬ Schedulable A (graph id) := by
  refine ⟨finite _,families_iff.mpr (pairs _ _),fun _ => policies _,?_⟩
  intro h
  obtain ⟨k,b⟩ := (schedule id A).mp h
  exact Nat.not_succ_le_self k (b (k+1))

end Comb

end TLCA12.Offset.RayTest
