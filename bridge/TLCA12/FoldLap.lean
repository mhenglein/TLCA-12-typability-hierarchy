import TLCA12.FoldWalk

/-! The successive positions of a walk are distinct cells, even
when their owners coincide. Select one incoming port per position. -/
namespace TLCA12.Offset.Fold.Tour
open Network Scheme Return
variable {X V E : Type} {G : Diagram V E X} (w : Tour G)

noncomputable def pin (i : Nat) := Classical.choose
  (w.pin_exists (min i w.last) (Nat.min_le_right ..))

theorem pin_spec (i : Nat) (hi : i ≤ w.last) :
    (w.layout.expand.slots (w.visit i))[i]? = some (w.pin i) ∧
    w.layout.expand.src (w.pin i) = w.visit (prev w.last i) ∧
    w.layout.port (w.pin i).1 (w.pin i).2 = w.port i := by
  have h := Classical.choose_spec (w.pin_exists (min i w.last) (Nat.min_le_right ..))
  change (w.layout.expand.slots (w.visit (min i w.last)))[min i w.last]? =
    some (w.pin i) ∧ w.layout.expand.src (w.pin i) = w.visit (prev w.last (min i w.last)) ∧
    w.layout.port (w.pin i).1 (w.pin i).2 = w.port (min i w.last) at h
  rwa [Nat.min_eq_left hi] at h

def index (c : w.layout.Cell) := c.2.val

theorem atVisit {i : Nat} (hi : i ≤ w.last) : w.index (w.visit i) = i := w.val hi

noncomputable def circuit : Circuit w.layout.expand.d where
  root := w.visit 0
  live c := ∃ i, i ≤ w.last ∧ c = w.visit i
  parent c := w.visit (prev w.last (w.index c))
  level := w.index
  start := ⟨0,Nat.zero_le _,rfl⟩
  link c h := by
    obtain ⟨i,hi,rfl⟩ := h
    rw [w.atVisit hi]
    refine ⟨List.mem_map.mpr ⟨w.pin i,?_,(w.pin_spec i hi).2.1⟩,
      _,w.before hi,rfl⟩
    exact List.mem_of_getElem? (w.pin_spec i hi).1
  down c h ne := by
    obtain ⟨i,hi,rfl⟩ := h
    rw [w.atVisit hi,w.atVisit (w.before hi)]
    cases i with
    | zero => exact False.elim (ne rfl)
    | succ i => exact Nat.lt_succ_self i

noncomputable def selected : Selection w.layout.expand where
  c := w.circuit
  edge c := w.pin (w.index c)
  slot := w.index
  get c h := by
    obtain ⟨i,hi,rfl⟩ := h
    rw [w.atVisit hi]
    exact (w.pin_spec i hi).1
  src c h := by
    obtain ⟨i,hi,rfl⟩ := h
    change w.layout.expand.src (w.pin (w.index (w.visit i))) =
      w.visit (prev w.last (w.index (w.visit i)))
    rw [w.atVisit hi]
    exact (w.pin_spec i hi).2.1

theorem segment (i : Nat) (hi : i ≤ w.last) :
    w.selected.Segment ((List.range (i+1)).map w.pin) (w.visit i) := by
  have sel : w.selected.edge (w.visit i) = w.pin i := congrArg w.pin (w.atVisit hi)
  induction i with
  | zero =>
    change w.selected.Segment [w.pin 0] _
    rw [← sel]
    exact .start
  | succ i ih =>
    have earlier := Nat.le_of_succ_le hi
    have e : w.selected.c.parent (w.visit (i+1)) = w.visit i := by
      change w.visit (prev w.last (w.index (w.visit (i+1)))) = _
      rw [w.atVisit hi]
      rfl
    rw [List.range_succ,List.map_append,List.map_singleton,← sel]
    refine .next ⟨_,hi,rfl⟩ ?_ ?_
    · intro eq
      have bad : w.index (w.visit (i+1)) = w.index (w.visit 0) := congrArg w.index eq
      rw [w.atVisit hi,w.atVisit (Nat.zero_le _)] at bad
      contradiction
    · rw [e]
      exact ih earlier (congrArg w.pin (w.atVisit earlier))

theorem lap : w.selected.Lap ((List.range (w.last+1)).map w.pin) := by
  change w.selected.Segment _ (w.visit (prev w.last (w.index (w.visit 0))))
  rw [w.atVisit (Nat.zero_le _)]
  exact w.segment w.last (Nat.le_refl _)

private theorem along {D : Alphabet X} {s t : List X} {l : List Nat}
    (bound : ∀ i ∈ l, i ≤ w.last) (run : Path D G.give G.take (l.map w.port) s t) :
    Path D w.layout.expand.give w.layout.expand.take (l.map w.pin) s t := by
  induction l generalizing s with
  | nil => exact run
  | cons i is ih =>
    obtain ⟨m,h,tail⟩ := run
    refine ⟨m,?_,ih (fun j hj => bound j (by simp [hj])) tail⟩
    change Replace D (G.give (w.layout.port (w.pin i).1 (w.pin i).2))
      (G.take (w.layout.port (w.pin i).1 (w.pin i).2)) s m
    rw [(w.pin_spec i (bound i (by simp))).2.2]
    exact h

theorem feedback {D : Alphabet X} (run : Twice D G.give G.take w.ports) :
    Feedback D w.layout.expand := by
  obtain ⟨s,m,t,l,r⟩ := run
  have bound : ∀ i ∈ List.range (w.last+1), i ≤ w.last :=
    fun _ hi => Nat.lt_succ_iff.mp (List.mem_range.mp hi)
  exact ⟨w.selected,_,w.lap,s,m,t,w.along bound l,w.along bound r⟩

end TLCA12.Offset.Fold.Tour
