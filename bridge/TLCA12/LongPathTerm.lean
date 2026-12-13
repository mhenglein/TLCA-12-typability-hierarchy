import TLCA12.AdapterCriterion
import TLCA12.CostRepeat

/-! Peng's test, with the two calls made at every input.
The head k combines the fields. The same function f appears in
all squaring calls and in the last observation. -/
namespace TLCA12.Offset.LongPath
open FomegaCollapse Network

def triple (a b c : Tm) := Tm.ap (.ap (.ap (.var 0) a) b) c

def calls (j : Nat) : Nat → Tm
  | 0 => .var 0
  | n+1 => triple (.ap (.var (n+2)) (Tm.seed j))
      (.ap (.var (n+2)) (Tm.square (.var 1))) (calls j n)

def node (j n : Nat) := Tm.lam (.lam (triple (calls j n) (.var 0) (Tm.tail j (.var 1))))

def labels {V : Type} (d : V → List V) (j : Nat) (v : V) : Tm := node j (d v).length

private theorem calls_normal (j n : Nat) : (calls j n).Normal := by
  have ok : (Tm.seed j).Normal := by cases j <;> simp [Tm.seed,Tm.D,Tm.K,Tm.Normal]
  induction n with
  | zero => trivial
  | succ n ih => simp [calls,triple,Tm.Normal,Tm.square,Tm.ren,ok,ih]

theorem normal (j n : Nat) : (node j n).Normal := by
  have last := Tm.tail_normal (f := .var 1) trivial (by simp) j
  simp [node,triple,Tm.Normal,calls_normal,last]

end TLCA12.Offset.LongPath
