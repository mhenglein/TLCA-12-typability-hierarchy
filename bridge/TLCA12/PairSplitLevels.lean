import TLCA12.PairSplitChange

/-! A lower bound can cross a slot only at an actual loss of uses.
Reachable levels give the least times for this particular construction. -/
namespace TLCA12.Offset.PairSplit
open FomegaCollapse Scheme PairShape Network

variable {K : List Kind} {r : Nat} {s t : KSub K K}
  {X V E : Type} {G : Diagram V E X} {p : V → Option Tm}
  {A : V → Con K .star} {B : E → Con K .star}
  {P Q : Con K .star} {S : V → Prop} {v : V} {e : E} {i j n : Nat}

inductive Reaches (G : Diagram V E X) (r : Nat) (t : KSub K K) (A : V → Con K .star) :
    V → Nat → Prop
  | zero (v : V) : Reaches G r t A v 0
  | next {u v : V} {i j : Nat} : Reaches G r t A u i → j ≤ i → Drop r t (A u) j →
      u ∈ G.d v → Reaches G r t A v (j+1)

theorem le_time (g : Common G p r s t A B) {k : V → Nat} (h : Timed G r t A k)
    (a : Reaches G r t A v i) : i ≤ k v := by
  induction a with
  | zero => exact Nat.zero_le _
  | @next u v i j _ le d edge ih =>
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp edge
    exact (interval g.bounded g.second (g.out _)).mp (h v e he) j d (Nat.lt_succ_of_le (Nat.le_trans le ih))

private theorem greatest {f : Nat → Prop} (start : f 0) {n} (h : ∀ i, f i → i ≤ n) :
    ∃ i, f i ∧ ∀ j, f j → j ≤ i := by
  induction n with
  | zero => exact ⟨0,start,h⟩
  | succ n ih =>
    by_cases a : f (n+1)
    · exact ⟨_,a,h⟩
    · apply ih
      intro i hi
      have ne : i ≠ n+1 := fun eq => a (eq ▸ hi)
      have := h i hi
      omega

theorem least (g : Common G p r s t A B)
    (b : ∀ v, ∃ n, ∀ i, Reaches G r t A v i → i ≤ n) :
    ∃ k, Timed G r t A k ∧ ∀ h, Timed G r t A h → ∀ v, k v ≤ h v := by
  have one (v) : ∃ i, Reaches G r t A v i ∧ ∀ j, Reaches G r t A v j → j ≤ i := by
    obtain ⟨n,h⟩ := b v
    exact greatest (.zero _) h
  obtain ⟨k,h⟩ := Classical.axiomOfChoice one
  refine ⟨k,?_,fun _ a v => le_time g a (h v).1⟩
  intro v e he
  apply (interval g.bounded g.second (g.out _)).mpr
  intro i d l
  exact (h v).2 _ (.next (h (G.src e)).1 (Nat.le_of_lt_succ l) d
    (List.mem_map.mpr ⟨e,he,rfl⟩))

theorem timed_iff (g : Common G p r s t A B) : (∃ k, Timed G r t A k) ↔
    ∀ v, ∃ n, ∀ i, Reaches G r t A v i → i ≤ n :=
  ⟨fun ⟨k,h⟩ v => ⟨k v,fun _ a => le_time g h a⟩,
   fun b => (least g b).elim (fun k h => ⟨k,h.1⟩)⟩

theorem unbounded (g : Common G p r s t A B) (c : Commute s t)
    (no : ¬ AtOrder r G.d p) : ∃ v, ∀ n, ∃ i, Reaches G r t A v i ∧ n < i := by
  classical
  apply Classical.byContradiction
  intro fail
  apply no
  have b : ∀ v, ∃ n, ∀ i, Reaches G r t A v i → i ≤ n := by
    intro v
    apply Classical.byContradiction
    intro h
    apply fail
    refine ⟨v,fun n => Classical.byContradiction fun e => ?_⟩
    exact h ⟨n,fun i a => Nat.le_of_not_lt (fun l => e ⟨i,a,l⟩)⟩
  obtain ⟨k,h⟩ := (timed_iff g).mpr b
  exact ⟨[],_,PairSplit.ordinary g c h⟩

end TLCA12.Offset.PairSplit
