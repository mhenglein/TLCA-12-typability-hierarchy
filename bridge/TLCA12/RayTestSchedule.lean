import TLCA12.RayTestHeight

/-! Separate the finite intersection requirement from a family of
linear inequalities, one per letter. Heights are local natural numbers. -/
namespace TLCA12.Offset.RayTest
open FomegaCollapse Scheme Network Adapter WalkTest CrossTest PairShape.Probe

variable {X V E : Type} {D : Alphabet X} {G : Diagram V E X}
  {s t : List X} {p : List E} {e : E} {u v : V} {x : X} {i j n : Nat}

private theorem sums {f g : X → Nat} (le : ∀ x, f x ≤ g x) (xs : List X) :
    (xs.map f).sum ≤ (xs.map g).sum := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons]
    exact Nat.add_le_add (le x) ih

variable [DecidableEq X]

theorem bounded (fin : FiniteInputs G) (h : ∀ x, HeightsAt G x) : ShortEnds D G := by
  classical
  obtain ⟨a,ha⟩ := Classical.axiomOfChoice h
  obtain ⟨ws,m⟩ := fin
  obtain ⟨n,b⟩ := Cyclic.ceiling List.length ws
  have all (e) (x) (hx : x ∈ G.take e) : x ∈ ws.flatten :=
    List.mem_flatten.mpr ⟨_,m e,hx⟩
  apply shortEnds_iff.mpr
  intro v
  refine ⟨(ws.flatten.map fun x => a x v + n).sum,?_⟩
  rintro p l ⟨t,r⟩
  obtain ⟨s,ok,inc,le⟩ := short all ha (fun e => b _ (m e)) r l
  exact ⟨s,ok,Nat.le_trans (letters_le inc) (sums le _)⟩

theorem schedule_iff (fin : FiniteInputs G) :
    Schedulable D G ↔ Pairs D G ∧ ∀ x, HeightsAt G x :=
  ⟨fun h => ⟨((CrossTest.schedule fin).mp h).2,needed h⟩,
    fun h => (CrossTest.schedule fin).mpr ⟨bounded fin h.2,h.1⟩⟩

end TLCA12.Offset.RayTest
