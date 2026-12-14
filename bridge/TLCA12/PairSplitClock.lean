import TLCA12.PairSplitRead

/-! Cut the outgoing dependencies of designated vertices. A local
height on the rest lets each client wait for all the needed declarations. -/
namespace TLCA12.Offset.PairSplit
open FomegaCollapse Scheme PairShape Network

variable {K : List Kind} {r : Nat} {s t : KSub K K}
  {X V E : Type} {G : Diagram V E X} {p : V → Option Tm}
  {A : V → Con K .star} {B : E → Con K .star}
  {P Q : Con K .star} {S : V → Prop} {v : V} {e : E} {i j n : Nat}

def After (G : Diagram V E X) (S : V → Prop) :=
  ∃ h : V → Nat, ∀ v u, u ∈ G.d v → ¬ S u → h u < h v

private def time (d : V → List V) (S : V → Prop) [DecidablePred S]
    (b : V → Nat) : Nat → V → Nat
  | 0,_ => 0
  | n+1,v => ((d v).map (fun u => if S u then b u else time d S b n u + 1)).sum

private theorem enough [DecidablePred S] {h : V → Nat}
    (lt : ∀ v u, u ∈ G.d v → ¬ S u → h u < h v)
    (b : V → Nat) (v : V) {n m : Nat} (x : h v < n) (y : h v < m) :
    time G.d S b n v = time G.d S b m v := by
  induction n generalizing v m with
  | zero => omega
  | succ n ih =>
    cases m with
    | zero => omega
    | succ m =>
      rw [time,time]
      congr 1
      apply List.map_congr_left
      intro u hu
      split
      · rfl
      · rename_i hn
        have := lt v u hu hn
        rw [ih u (m := m) (by omega) (by omega)]

private theorem below {a : Nat} {xs : List Nat} (m : a ∈ xs) : a ≤ xs.sum := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    rw [List.sum_cons]
    rcases List.mem_cons.mp m with rfl|mem
    · omega
    · exact Nat.le_trans (ih mem) (Nat.le_add_left ..)

theorem times (ok : After G S) (b : V → Nat) :
    ∃ k : V → Nat, ∀ v u, u ∈ G.d v →
      (S u ∧ b u ≤ k v) ∨ (¬ S u ∧ k u < k v) := by
  classical
  obtain ⟨h,lt⟩ := ok
  let k v := time G.d S b (h v+1) v
  refine ⟨k,?_⟩
  intro v u hu
  let f (u) := if S u then b u else time G.d S b (h v) u + 1
  have h1 : f u ≤ k v := below (xs := (G.d v).map f) (List.mem_map.mpr ⟨u,hu,rfl⟩)
  by_cases mark : S u
  · exact .inl ⟨mark,by simpa only [f,ite_eq_left mark] using h1⟩
  · have eq := enough (G := G) lt b u (lt v u hu mark) (Nat.lt_succ_self _)
    simp only [f,ite_eq_right mark,eq] at h1
    exact .inr ⟨mark,h1⟩

end TLCA12.Offset.PairSplit
