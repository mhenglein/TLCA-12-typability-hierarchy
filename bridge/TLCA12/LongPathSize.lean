import TLCA12.LongPathTerm

/-! The size depends on the selected order and local arity,
without a factor for the length of a path or a period. -/
namespace TLCA12.Offset.LongPath
open FomegaCollapse Tm

private theorem restSize (j : Nat) (t : Tm) :
    (tail (j+1) t).nodes = t.nodes + 8*j+4 := by
  induction j generalizing t with
  | zero => simp [tail,nodes,seed,K]
  | succ j ih =>
    rw [tail,ih]
    simp [seed,nodes,D]
    omega

theorem callsSize (j n : Nat) :
    (calls j n).nodes = 1 + (14+(seed j).nodes)*n := by
  induction n with
  | zero => simp [calls,nodes]
  | succ n ih =>
    simp only [calls,triple,nodes,square,Tm.ren,ih,Nat.mul_succ]
    omega

theorem sizeZero (n : Nat) : (node 0 n).nodes = 9 + 17*n := by
  simp only [node,triple,nodes,callsSize,tail,seed,K]
  omega

theorem sizeSucc (j n : Nat) : (node (j+1) n).nodes = 8*(j+1)+5+21*n := by
  simp only [node,triple,nodes,callsSize,restSize,seed,D]
  omega

end TLCA12.Offset.LongPath
