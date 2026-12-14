import TLCA12.PairShapeMinimum

/-! A bound on incoming path lengths may depend on the vertex.
Without one, finite incoming lists give a nonempty set in which
every vertex has a predecessor. No global finiteness is required. -/
namespace TLCA12.Offset.PairShape
open FomegaCollapse Network Scheme Adapter

variable {V E X : Type} {d : V → List V} {G : Diagram V E X}
  {p : V → Option Tm} {r : Nat}

def Heights (d : V → List V) :=
  ∃ h : V → Nat, ∀ v u, u ∈ d v → h u < h v

private def Bounds (d : V → List V) (v : V) (n : Nat) :=
  ∀ u k, Walk d u v k → k ≤ n

private theorem least {v : V} (h : ∃ n, Bounds d v n) :
    ∃ n, Bounds d v n ∧ ∀ j, Bounds d v j → n ≤ j := by
  obtain ⟨n,hn⟩ := h
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases e : ∃ j, j < n ∧ Bounds d v j
    · obtain ⟨j,lt,b⟩ := e
      exact ih j lt b
    · exact ⟨n,hn,fun j b => Nat.le_of_not_lt (fun lt => e ⟨j,lt,b⟩)⟩

theorem heights_iff :
    Heights d ↔ ∀ v, ∃ n, ∀ u k, Walk d u v k → k ≤ n := by
  constructor
  · rintro ⟨h,g⟩ v
    refine ⟨h v,?_⟩
    intro u k walk
    induction walk with
    | nil => exact Nat.zero_le _
    | snoc _ e ih => exact Nat.lt_of_le_of_lt ih (g _ _ e)
  · intro b
    obtain ⟨h,g⟩ := Classical.axiomOfChoice (fun v => least (d := d) (v := v) (b v))
    refine ⟨h,?_⟩
    intro v u e
    have pos := (g v).1 _ _ (.snoc .nil e)
    have le : h u ≤ h v - 1 := by
      apply (g u).2
      intro w k path
      exact Nat.le_sub_one_of_lt ((g v).1 _ _ (.snoc path e))
    omega

private theorem gather (us : List V) (h : ∀ u ∈ us, ∃ n, Bounds d u n) :
    ∃ n, ∀ u ∈ us, Bounds d u n := by
  induction us with
  | nil => exact ⟨0,by simp⟩
  | cons u us ih =>
    obtain ⟨n,b⟩ := h u List.mem_cons_self
    obtain ⟨m,c⟩ := ih (fun v hv => h v (List.mem_cons_of_mem _ hv))
    refine ⟨n+m,?_⟩
    intro v hv w k path
    rcases List.mem_cons.mp hv with rfl|mem
    · exact Nat.le_trans (b _ _ path) (Nat.le_add_right ..)
    · exact Nat.le_trans (c v mem _ _ path) (Nat.le_add_left ..)

theorem endless (no : ¬ Heights d) :
    ∃ R : V → Prop, (∃ v, R v) ∧ ∀ v, R v → ∃ u ∈ d v, R u := by
  classical
  let R (v : V) := ¬ ∃ n, Bounds d v n
  refine ⟨R,Classical.byContradiction (fun empty => no (heights_iff.mpr
    (fun v => Classical.byContradiction (fun bad => empty ⟨v,bad⟩)))),?_⟩
  intro v hv
  apply Classical.byContradiction
  intro empty
  obtain ⟨n,b⟩ := gather (d := d) (d v) (fun u e =>
    Classical.byContradiction (fun bad => empty ⟨u,e,bad⟩))
  apply hv
  refine ⟨n+1,?_⟩
  intro w k h
  cases h with
  | nil => exact Nat.zero_le _
  | snoc path e => exact Nat.succ_le_succ (b _ e _ _ path)

end TLCA12.Offset.PairShape
