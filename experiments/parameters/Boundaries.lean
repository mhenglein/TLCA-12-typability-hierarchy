import TLCA12.ParameterDetermine

/-! Boundary evaluations on explicit patterns. From bridge/, use
`LEAN_NUM_THREADS=1 lake env lean -j1 -DwarningAsError=true ../experiments/parameters/Boundaries.lean`
after building TLCA12.ParameterDetermine. -/
open TLCA12.Offset.Pattern TLCA12.Offset.Pattern.Parameter
private def x : Form Nat := .hole 0
private def y : Form Nat := .hole 1
private def a : Form Nat := .arr x x

#guard width ([] : Pairs Bool) == some 0
#guard width [(a,y),(y,a)] == some 0
#guard width [(x,a)] == some 1
#guard width [(x,a),(a,x)] == none
#guard useWidth x a == some 0
#guard useWidth a x == some 1
#guard useWidth a y == some 0
#guard useWidth (.arr x a) (.arr a x) == none
#guard useWidth (lhs 1) (rhs 1) == some 1
#guard useWidth (lhs 2) (rhs 2) == some 1
#guard width Pairs.double == some 1
