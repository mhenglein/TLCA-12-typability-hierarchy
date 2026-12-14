import TLCA12.RayTestCriterion

/-! A comb with arbitrary finite teeth. Heights see all the teeth at
once. Any two walks can still end together. -/
namespace TLCA12.Offset.RayTest
open FomegaCollapse Scheme Network Adapter WalkTest CrossTest PairShape.Probe

variable {X V E : Type} {D : Alphabet X} {G : Diagram V E X}
  {s t : List X} {p : List E} {e : E} {u v : V} {x : X} {i j n : Nat}

namespace Comb

inductive Port
  | link (n : Nat)
  | row (n m : Nat)
deriving DecidableEq

def graph (f : Nat → Nat) : Diagram (Nat × Nat) Port Unit where
  slots
    | (n,0) => [.link n,.row n (f n)]
    | (_,1) => []
    | (n,m+2) => [.row n m]
  src
    | .link n => (n+1,0)
    | .row n m => (n,m+1)
  give _ := []
  take
    | .link _ => []
    | .row _ _ => [()]

variable (f : Nat → Nat) (A : Alphabet Unit)

theorem finite : FiniteInputs (graph f) := by
  refine ⟨[[],[()]],?_⟩
  intro e
  cases e <;> simp [graph]

private theorem endAt (p : List Port) (k : Nat) (le : p.length ≤ k) :
    ends A (graph f) p (List.replicate k ()) := by
  induction p generalizing k with
  | nil => exact ⟨_,Same.refl _⟩
  | cons e p ih =>
    rw [List.length_cons] at le
    cases e with
    | link n =>
      exact extend.mpr ⟨_,ih k (by omega),_,.refl _,.refl _⟩
    | row n m =>
      cases k with
      | zero => omega
      | succ k =>
        rw [List.replicate_succ]
        exact extend.mpr ⟨_,ih k (by omega),_,.refl _,.refl _⟩

theorem pairs : Pairs A (graph f) := by
  apply both_iff.mpr
  intro _ p q _ _
  exact ⟨_,endAt f A p _ (Nat.le_max_left p.length q.length),
    endAt f A q _ (Nat.le_max_right ..)⟩

theorem heights : HeightsAt (graph f) () ↔ ∃ k, ∀ n, f n ≤ k := by
  constructor
  · rintro ⟨h,b⟩
    have row (n m : Nat) : m ≤ h (n,m+1) := by
      induction m with
      | zero => omega
      | succ m ih =>
        have c := b (n,m+2) (.row n m) List.mem_cons_self
        simp [Cost,graph] at c
        exact Nat.le_trans (Nat.succ_le_succ ih) c
    have main (n : Nat) : h (n,0) ≤ h (0,0) := by
      induction n with
      | zero => exact Nat.le_refl _
      | succ n ih =>
        have c := b (n,0) (.link n) List.mem_cons_self
        simp [Cost,graph] at c
        omega
    refine ⟨h (0,0),fun n => ?_⟩
    have c := b (n,0) (.row n (f n)) (by simp [graph])
    simp [Cost,graph] at c
    have := row n (f n)
    have := main n
    omega
  · rintro ⟨k,b⟩
    let h : Nat × Nat → Nat
      | (_,0) => k+1
      | (_,m+1) => m
    refine ⟨h,?_⟩
    rintro ⟨n,(_|_|m)⟩ e he
    · simp [graph] at he
      rcases he with rfl|rfl <;> simp [Cost,graph,h,b]
    · simp [graph] at he
    · obtain rfl : e = Port.row n m := by simpa [graph] using he
      simp [Cost,graph,h]

theorem schedule : Schedulable A (graph f) ↔ ∃ k, ∀ n, f n ≤ k := by
  rw [RayTest.schedule_iff (finite f)]
  exact ⟨fun h => (heights f).mp (h.2 ()),
    fun h => ⟨pairs f A,fun _ => (heights f).mpr h⟩⟩

end Comb

end TLCA12.Offset.RayTest
