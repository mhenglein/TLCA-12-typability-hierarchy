import TLCA12.DecisionForms

/-! Direct evaluations of the verified code. Run with Lean from bridge/. -/
open TLCA12.Offset.Pattern TLCA12.Offset.Pattern.Decision

private def classify {V : Type} [DecidableEq V] (D : Input V) :=
  (D.test 0, D.test 1)

#guard classify (⟨[],[],[]⟩ : Input (Fin 0)) == (true,true)
-- A nonzero period without any descent is harmless.
#guard classify (⟨[0,0],[],[(0,0)]⟩ : Input (Fin 1)) == (true,true)
#guard classify (⟨[0],[(0,0,0)],[]⟩ : Input (Fin 1)) == (false,false)
-- A period at 0 projects to 1. There it destroys a positive return.
#guard classify (⟨List.finRange 3,[(0,1,1),(1,2,2)],[(0,0),(2,1)]⟩ :
  Input (Fin 3)) == (false,false)

private def chain : Input (Fin 6) :=
  ⟨List.finRange 6, [(0,1,2)], [(1,3),(3,0),(0,4),(4,5),(5,2)]⟩

-- One child step from 0 back to 0 costs exactly 2 or -3.
#guard chain.one true (lookup .absent chain.saved) 0 0 == .fixed (-3)
#guard chain.one false (lookup .absent chain.saved) 0 0 == .fixed (-2)
#guard chain.report.lo 0 0 == .unbounded
#guard chain.report.hi 0 0 == .unbounded
#guard classify chain == (false,false)

private def two (a b : Fin 4) : Input (Fin 4) :=
  ⟨List.finRange 4, [(0,1,a),(2,3,b)], [(1,0),(2,3)]⟩

-- Positive at 0, negative at 2. Disconnected, one direction, both directions.
#guard (two 1 3).report.lo 0 0 == .fixed 1
#guard (two 1 3).report.hi 2 2 == .fixed 1
#guard (two 1 3).report.lo 0 2 == .empty
#guard classify (two 1 3) == (true,true)
#guard classify (two 2 3) == (false,true)
#guard classify (two 2 0) == (false,false)

open TLCA12.Offset.Pattern.Pairs
#guard check ([] : Pairs Bool) 0
#guard !check double 0 && check double 1
#guard !check [(left,right)] 0 && check [(left,right)] 1
