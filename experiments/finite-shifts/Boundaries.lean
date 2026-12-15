import TLCA12.DecisionForms

/-! Scope checks for the signed extrema and the graph enumeration premise. -/
open TLCA12.Offset.Pattern TLCA12.Offset.Pattern.Decision

-- Only 0 has a fork. The sole descent reaches 3 via 1 or 2, with
-- weights 1 and -1. No link leads back to 0 for another descent.
-- The two signed minima bracket zero without witnessing a zero path.
private def gap : Input (Fin 4) :=
  ⟨List.finRange 4, [(0,1,2)], [(1,3),(3,2)]⟩

#guard gap.report.lo 0 3 == .fixed (-1)
#guard gap.report.hi 0 3 == .fixed (-1)
#guard gap.report.lo 0 0 == .empty
#guard gap.test 0

-- Every return to 0 has positive weight. The upper side stores
-- the minimum after negation, so repetition makes it unbounded.
private def positive : Input (Fin 2) :=
  ⟨[0,1], [(0,1,1)], [(1,0)]⟩

#guard positive.report.lo 0 0 == .fixed 1
#guard positive.report.hi 0 0 == .unbounded
#guard positive.test 0 && positive.test 37

-- Deliberately violate Full by hiding the only zero return.
-- Input.correct applies to the second enumeration alone.
private def hidden (vs : List (Fin 2)) : Input (Fin 2) :=
  ⟨vs, [(1,1,1)], []⟩

#guard (hidden [0]).test 1
#guard !(hidden [0,1]).test 1
