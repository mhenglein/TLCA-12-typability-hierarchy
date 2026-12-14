import TLCA12.PairShapeBoundary

/-! Heights remove both commuting forms, including on infinite
networks. Every failure already has two-node normal terms. -/
namespace TLCA12.Offset.PairShape
open FomegaCollapse Network Scheme Adapter

variable {V E X : Type} {d : V → List V} {G : Diagram V E X}
  {p : V → Option Tm} {r : Nat}

private theorem waiting (h : Heights G.d) :
    Schedulable Checks.commuting (withWords G [false] [true]) := by
  obtain ⟨k,g⟩ := h
  refine ⟨fun v => List.replicate (k v) true,?_⟩
  intro v e he
  have lt := g v (G.src e) (List.mem_map.mpr ⟨e,he,rfl⟩)
  let i := k (G.src e)
  have time : k v = (i + (k v - (i+1))) + 1 := by unfold i; omega
  let a := List.replicate i true
  let b := List.replicate (k v - (i+1)) true
  refine ⟨a ++ b,false::b,?_,?_⟩
  · change Same _ (List.replicate (k v) true) (true :: (a ++ b))
    conv => lhs; rw [time,List.replicate_succ,← List.replicate_append_replicate]
    exact .refl _
  · exact across (D := Checks.commuting) (a := false) (v := a) (by
      intro x hx
      obtain ⟨_,rfl⟩ := List.mem_replicate.mp hx
      exact Bool.false_ne_true) b

theorem two_ordinary (good : Heights G.d) : Two G p r ↔ AtOrder r G.d p :=
  commuting_test.trans (Offset.iff_order (waiting good))

theorem one_ordinary (good : Heights G.d) : One G p r ↔ AtOrder r G.d p :=
  ⟨fun h => (two_ordinary good).mp h.two,ordinary⟩

theorem one_boundary (G : Diagram V E X) (r : Nat) :
    (∀ p, One G p r → AtOrder r G.d p) ↔ Heights G.d := by
  refine ⟨?_,fun h _ => (one_ordinary h).mp⟩
  intro all
  apply Classical.byContradiction
  intro bad
  obtain ⟨m,_,yes,no⟩ := small G bad
  exact no (all _ (yes r)).omega

theorem two_boundary (G : Diagram V E X) (r : Nat) :
    (∀ p, Two G p r → AtOrder r G.d p) ↔ Heights G.d :=
  ⟨fun h => (one_boundary G r).mp (fun p f => h p f.two), fun h _ => (two_ordinary h).mp⟩

theorem free_boundary (G : Diagram V E X) (r : Nat) :
    (∀ p, AnyPair G p r → AtOrder r G.d p) ↔ Shallow G :=
  ⟨fun h => (boundary G r).mp (fun p f => (ordinary (G := G) (h p f)).two),
    fun h _ => (any_ordinary h).mp⟩

end TLCA12.Offset.PairShape
