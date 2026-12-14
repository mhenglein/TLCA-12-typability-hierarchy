import TLCA12.AperiodicWindow

/-! Characterization of existence of a successful closed walk,
including the converse by finite simulation of two whole periods. -/
namespace TLCA12.Offset.Aperiodic.Machine
open Scheme Return LongPath Fold
variable {V A : Type} (M : Machine V A)

theorem advance (c : Config V A) (n : Nat) : M.run c (n+1) = M.step (M.run c n) := by
  induction n generalizing c with
  | zero => rfl
  | succ i ih => exact ih (M.step c)

theorem orbit (h : M.Periodic) :
    ∃ l : List (Config V A), l ≠ [] ∧ ∀ x ∈ l, M.step x ∈ l := by
  obtain ⟨c,n,p⟩ := h
  let l := (List.range (n+1)).map (M.run c)
  refine ⟨l,by simp [l,List.range_eq_nil],?_⟩
  intro x hx
  obtain ⟨i,m,rfl⟩ := List.mem_map.mp hx
  rw [← advance]
  have lt := List.mem_range.mp m
  by_cases e : i = n
  · subst i; rw [p]
    exact List.mem_map.mpr ⟨0,List.mem_range.mpr (by omega),rfl⟩
  · exact List.mem_map.mpr ⟨i+1,List.mem_range.mpr (by omega),rfl⟩

def event (c : Config V A) (i : Nat) := ((M.run c i).1,M.read (M.run c i))

theorem sequence (c : Config V A) (n : Nat) : (List.range n).map (M.event c) = M.events c n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ,List.map_append,ih,events_add]
    rfl

variable [DecidableEq V] (ports : List (V × A))

theorem tour_of_period (all : ∀ e, e ∈ ports) (h : M.Periodic) :
    ∃ w : Tour (M.graph ports),
      Twice (stacks A) (M.graph ports).give (M.graph ports).take w.ports := by
  obtain ⟨c,n,p⟩ := h
  have edge (i : Nat) : ∃ k : Nat, ((M.graph ports).slots (M.run c (i+1)).1)[k]? =
      some (M.event c i) := by
    rw [advance]
    exact List.mem_iff_getElem?.mp (List.mem_filter.mpr ⟨all _,decide_eq_true rfl⟩)
  let w : Tour (M.graph ports) := {
    last := n
    owner := fun i => (M.run c (i+1)).1
    port := M.event c
    slot := fun i => Classical.choose (edge i)
    atSlot := fun i _ => Classical.choose_spec (edge i)
    link := by
      intro i _
      cases i with
      | zero => change c.1 = (M.run c (n+1)).1; rw [p]
      | succ i => rfl
  }
  obtain ⟨s,hs⟩ := window ((n+1)+(n+1)) c.2
  obtain ⟨t,path⟩ := M.finite_path ports c hs
  rw [events_add,p] at path
  obtain ⟨u,b,d⟩ := concat.mp path
  refine ⟨w,pack s,u,t,?_⟩
  change Path _ _ _ ((List.range (n+1)).map (M.event c)) _ _ ∧
    Path _ _ _ ((List.range (n+1)).map (M.event c)) _ _
  rw [sequence]
  exact ⟨b,d⟩

theorem tour_iff [DecidableEq A] (all : ∀ e, e ∈ ports) :
    (∃ w : Tour (M.graph ports),
      Twice (stacks A) (M.graph ports).give (M.graph ports).take w.ports) ↔ M.Periodic :=
  ⟨fun ⟨w,h⟩ => M.periodic_of_tour ports w h, M.tour_of_period ports all⟩

end TLCA12.Offset.Aperiodic.Machine
