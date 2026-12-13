import TLCA12.LongPathHierarchy
import TLCA12.LongPathSize

/-! A repeatable tour supplies the new hypothesis. In particular
one need not know the tour to write down a separating labelling. -/
namespace TLCA12.Offset.LongPath
open Scheme Return Fold Network

variable {V E X : Type} {G : Diagram V E X} {D : Alphabet X}
  {u v z : V} {es fs : List E} {n : Nat}

theorem Route.append (a : Route G u es v) (b : Route G v fs z) : Route G u (es ++ fs) z := by
  induction a with
  | nil => exact b
  | cons mem _ ih => exact .cons mem (ih b)

theorem Route.take (a : Route G u es v) (n : Nat) :
    ∃ z, Route G u (es.take n) z := by
  induction a generalizing n with
  | nil v => exact ⟨v,by simp; exact .nil _⟩
  | cons mem _ ih =>
    cases n with
    | zero => exact ⟨_,.nil _⟩
    | succ n =>
      obtain ⟨z,h⟩ := ih n
      exact ⟨z,.cons mem h⟩

theorem cycle (w : Tour G) : Route G (w.owner w.last) w.ports (w.owner w.last) := by
  have step (i : Nat) (le : i ≤ w.last) :
      Route G (w.owner (prev w.last i)) [w.port i] (w.owner i) := by
    rw [← w.link i le]
    exact .cons (List.mem_of_getElem? (w.atSlot i le)) (.nil _)
  have aux (i : Nat) (le : i ≤ w.last) :
      Route G (w.owner w.last) ((List.range (i+1)).map w.port) (w.owner i) := by
    induction i with
    | zero => exact step _ le
    | succ i ih =>
      rw [List.range_succ,List.map_append,List.map_singleton]
      exact (ih (by omega)).append (step _ le)
  exact aux _ (Nat.le_refl _)

theorem fromTour [DecidableEq X] (w : Tour G) (ok : Twice D G.give G.take w.ports) :
    Long D G := by
  have many {n : Nat} {s t : List X} (h : Laps D G.give G.take w.ports n s t) :
      ∃ es, n ≤ es.length ∧ Route G (w.owner w.last) es (w.owner w.last) ∧
        Path D G.give G.take es s t := by
    induction n generalizing t with
    | zero =>
      cases (show s = t from h)
      exact ⟨[],Nat.le_refl _,.nil _,.refl _⟩
    | succ i ih =>
      obtain ⟨m,r,p⟩ := h
      obtain ⟨es,le,a,b⟩ := ih r
      refine ⟨es ++ w.ports,?_,a.append (cycle w),concat.mpr ⟨m,b,p⟩⟩
      simp only [List.length_append,Tour.ports,List.length_map,List.length_range]
      omega
  intro k
  obtain ⟨s,t,p⟩ := repeatable ok k
  obtain ⟨es,le,a,b⟩ := many p
  obtain ⟨z,hz⟩ := a.take k
  have split : Path D G.give G.take (es.take k ++ es.drop k) s t := by simpa using b
  obtain ⟨m,h,_⟩ := concat.mp split
  exact ⟨_,_,_,_,_,by simp [Nat.min_eq_left le],hz,h⟩

theorem uniform_iff [DecidableEq X] (fin : FiniteGraph V) (ports : FiniteGraph E)
    {a b : List X} (same : Adapter.Uniform G a b) :
    Long D G ↔ ¬ Acyclic G.d ∧ Compatible D a b := by
  rw [← Adapter.walk_iff fin ports same]
  constructor
  · intro h
    apply (Adapter.failure_iff fin ports same (Nat.le_refl 1)).mp
    intro all
    apply obstruct fin ports h (maximal D G) 1
    exact fun f _ p => all _ p
  · rintro ⟨w,ok⟩
    exact fromTour w ok

end TLCA12.Offset.LongPath
