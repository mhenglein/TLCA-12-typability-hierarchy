import TLCA12.WalkTestAccept
import TLCA12.WalkTestReject

/-! Run a finite list of nonempty tests in parallel. The family and the
wiring determine the same labelling at all orders and for all word assignments. -/
namespace TLCA12.Offset.WalkTest
open FomegaCollapse Scheme Return

variable {X V E : Type} {D : Alphabet X} {G : Diagram V E X}
  {s t : List X} {p : List E} {e : E} {v : V} {K : List Kind} {r : Nat}


variable [DecidableEq E] {tests : List (List E)}

def test (G : Diagram V E X) (tests : List (List E)) :=
  let ms := tests.map List.reverse
  labels G (histories ms) ms

theorem fixed {Y : Type} (G : Diagram V E X) (a b : E → List Y) (tests : List (List E)) :
    test (Diagram.mk G.slots G.src a b) tests = test G tests := sameProgram G a b _ _

theorem total (G : Diagram V E X) (tests : List (List E)) (v : V) :
    ∃ x, test G tests v = some x ∧ x.Normal := ⟨_,rfl,normal G _ _ v⟩

private theorem clear : Clear D G (tests.map List.reverse) ↔
    ∀ p ∈ tests, ¬ feasible D G p := by
  rw [clear_iff]
  constructor
  · intro h p hp
    simpa using h _ (List.mem_map.mpr ⟨p,hp,rfl⟩)
  · intro h p hp
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
    simpa using h q hq

theorem avoid (ne : [] ∉ tests) (sol : At D r G (test G tests)) :
    ∀ p ∈ tests, ¬ feasible D G p := by
  apply clear.mp
  apply reject sol (covers _)
  simpa using ne

theorem build [DecidableEq X] (fin : PairShape.Probe.FiniteInputs G)
    (none : ∀ p ∈ tests, ¬ feasible D G p) : Dual.Literal D r G (test G tests) :=
  accept fin (covers _) (clear.mpr none)

theorem criterion [DecidableEq X] (fin : PairShape.Probe.FiniteInputs G) (ne : [] ∉ tests) :
    At D r G (test G tests) ↔ ∀ p ∈ tests, ¬ feasible D G p :=
  ⟨avoid ne,fun h => (build fin h).test⟩

theorem literal [DecidableEq X] (fin : PairShape.Probe.FiniteInputs G) (ne : [] ∉ tests) :
    Dual.Literal D r G (test G tests) ↔ ∀ p ∈ tests, ¬ feasible D G p :=
  ⟨fun h => avoid ne h.test,build fin⟩

end TLCA12.Offset.WalkTest
