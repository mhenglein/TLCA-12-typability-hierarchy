import TLCA12.WalkTestCriterion

/-! Solvability of all the tests transfers precisely when feasibility
of the nonempty lists transfers in the reverse direction. The orders can differ. -/
namespace TLCA12.Offset.WalkTest
open FomegaCollapse Scheme Return

variable {X V E : Type} {D : Alphabet X} {G : Diagram V E X}
  {s t : List X} {p : List E} {e : E} {v : V} {K : List Kind} {r : Nat}


variable {Y : Type} {F : Alphabet Y} {H : Diagram V E Y} {i j : Nat}

def Included (D : Alphabet X) (G : Diagram V E X) (F : Alphabet Y) (H : Diagram V E Y) :=
  ∀ p, p ≠ [] → feasible D G p → feasible F H p

variable [DecidableEq E]

def TestTransfer (D : Alphabet X) (i : Nat) (G : Diagram V E X)
    (F : Alphabet Y) (j : Nat) (H : Diagram V E Y) :=
  ∀ tests, [] ∉ tests → At D i G (test G tests) → At F j H (test H tests)

theorem necessary [DecidableEq X] (fin : PairShape.Probe.FiniteInputs G)
    (pass : ∀ tests, [] ∉ tests → Dual.Literal D i G (test G tests) →
      At F j H (test H tests)) : Included F H D G := by
  intro p ne h
  apply Classical.byContradiction
  intro no
  have mem : [] ∉ [p] := by simpa using Ne.symm ne
  have ok : Dual.Literal D i G (test G [p]) :=
    build fin (by simpa using no)
  exact avoid mem (pass _ mem ok) _ List.mem_cons_self h

theorem transfer [DecidableEq X] [DecidableEq Y]
    (fin : PairShape.Probe.FiniteInputs G) (fin' : PairShape.Probe.FiniteInputs H) :
    TestTransfer D i G F j H ↔ Included F H D G := by
  constructor
  · exact fun h => necessary fin (fun tests ne sol => h tests ne sol.test)
  · intro inc tests ne sol
    apply (criterion fin' ne).mpr
    intro p hp fp
    exact avoid ne sol p hp (inc p (fun eq => ne (eq ▸ hp)) fp)

def NormalTransfer (D : Alphabet X) (i : Nat) (G : Diagram V E X)
    (F : Alphabet Y) (j : Nat) (H : Diagram V E Y) :=
  ∀ m : V → Option Tm, (∀ v, ∃ x : Tm, m v = some x ∧ x.Normal) → At D i G m → At F j H m

theorem invariant [DecidableEq X] (fin : PairShape.Probe.FiniteInputs G)
    {a b : E → List Y}
    (pass : NormalTransfer D i G F j (Diagram.mk G.slots G.src a b)) :
    Included F (Diagram.mk G.slots G.src a b) D G := by
  apply necessary (i := i) (j := j) fin
  intro tests _ sol
  rw [fixed]
  exact pass _ (total G tests) sol.test

end TLCA12.Offset.WalkTest
