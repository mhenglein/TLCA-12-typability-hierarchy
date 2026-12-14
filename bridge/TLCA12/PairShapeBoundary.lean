import TLCA12.PairShapeProbeCriterion
import TLCA12.PairShapeSmall
import TLCA12.SchemeTests

/-! Canonical two-letter presentations and the exact boundary
between arbitrary and commuting pairs. -/
namespace TLCA12.Offset.PairShape
open FomegaCollapse Network Scheme Adapter

variable {V E X : Type} {d : V → List V} {G : Diagram V E X}
  {p : V → Option Tm} {r : Nat}

private abbrev test (G : Diagram V E X) := withWords G [false] [true]

private theorem uniform (G : Diagram V E X) : Uniform (test G) [false] [true] :=
  ⟨fun _ => rfl,fun _ => rfl⟩

private theorem left : ¬ Divides Checks.commuting [true] [false] := by
  rintro ⟨q,e⟩
  have eq := e.watch_eq (Checks.commuting.same true)
  simp [watch] at eq

private theorem right : ¬ Divides Checks.commuting [false] [true] := by
  rintro ⟨q,e⟩
  have eq := e.watch_eq (Checks.commuting.same false)
  simp [watch] at eq

theorem free_test : AnyPair G p r ↔ At Checks.any r (withWords G [false] [true]) p := by
  rw [any_iff (uniform G) Checks.apart]
  constructor <;> rintro ⟨K,s,t,A,B,g⟩ <;>
    exact ⟨K,s,t,A,B,g.bounded,g.first,g.second,g.out,g.input,g.term,g.edge⟩

theorem commuting_test : Two G p r ↔ At Checks.commuting r (withWords G [false] [true]) p := by
  rw [two_iff (uniform G) Checks.related left right]
  constructor <;> rintro ⟨K,s,t,A,B,g,c⟩ <;>
    exact ⟨K,s,t,A,B,⟨g.bounded,g.first,g.second,g.out,g.input,g.term,g.edge⟩,c⟩

theorem probe_any (G : Diagram V E X) (r : Nat) : AnyPair G (Probe.labels G.d) r :=
  free_test.mpr ((Probe.uniform (uniform G)).mpr (.inr Checks.apart))

theorem probe_two (G : Diagram V E X) (r : Nat) :
    Two G (Probe.labels G.d) r ↔ Shallow G := by
  rw [commuting_test]
  change At Checks.commuting r (test G) (Probe.labels (test G).d) ↔ _
  rw [Probe.uniform (uniform G)]
  exact ⟨fun h => h.resolve_right (fun no => no Checks.related),Or.inl⟩

theorem any_ordinary (short : Shallow G) : AnyPair G p r ↔ AtOrder r G.d p :=
  free_test.trans (Offset.iff_order (shortSchedule (uniform G) short))

theorem boundary (G : Diagram V E X) (r : Nat) :
    (∀ p, AnyPair G p r → Two G p r) ↔ Shallow G := by
  refine ⟨fun h => (probe_two G r).mp (h _ (probe_any G r)),?_⟩
  intro short p h
  exact (ordinary (G := G) ((any_ordinary short).mp h)).two

end TLCA12.Offset.PairShape
