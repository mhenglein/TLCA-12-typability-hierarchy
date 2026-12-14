import TLCA12.PairShapeProbePath
import TLCA12.PairShapeProbeSupply

/-! At any order there is a single total normal labelling of
the wiring testing for feasible walks of length two. The labelling
itself needs no alphabet, words, types or finiteness proofs. -/
namespace TLCA12.Offset.PairShape.Probe
open FomegaCollapse Scheme Fold

variable {X V E : Type} {G : Diagram V E X} {D : Alphabet X}
  {K : List Kind} {r i j : Nat} {v : V} {e f : E}

variable [DecidableEq X]

theorem literal_iff (fin : FiniteInputs G) :
    Dual.Literal D r G (labels G.d) ↔ ¬ TwoSteps D G :=
  ⟨fun h => absent h.test,fun h => accept fin (blocked_iff.mpr h)⟩

theorem criterion (fin : FiniteInputs G) :
    At D r G (labels G.d) ↔ ¬ TwoSteps D G :=
  ⟨absent,fun h => ((literal_iff fin).mpr h).test⟩

theorem uniform {a b : List X} (same : Adapter.Uniform G a b) :
    At D r G (labels G.d) ↔ Adapter.Shallow G ∨ ¬ Compatible D a b := by
  have fin : FiniteInputs G := ⟨[b],fun e => by simp [same.take]⟩
  rw [criterion fin,← blocked_iff]
  constructor
  · intro h
    by_cases cmp : Compatible D a b
    · left
      intro v f hf
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro e he
      apply h v f hf e he
      rw [same.take,same.give]
      exact fun x y d => (cmp x y d).symm
    · exact .inr cmp
  · rintro (short|bad) v f hf e he cmp
    · rw [short v f hf] at he
      contradiction
    · rw [same.take,same.give] at cmp
      exact bad (fun x y d => (cmp x y d).symm)

end TLCA12.Offset.PairShape.Probe
