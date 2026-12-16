import TLCA12.ParameterFamilies

/-! Charge a register with a inputs the number of complete bit words.
This extra invariant will allow short prefix addresses at different depths. -/
namespace TLCA12.Offset.Pattern.Parameter.Motion
open TLCA12.Cost FomegaCollapse Spine Scheme SpanTest Mismatch Mismatch.Selector Compact
variable {V W Z K : List Kind} {i j k : Kind}
variable {a b h jn n m p q r u L : Nat}

namespace Bundle

def weight : Bundle → Nat
  | .one k => 2^k
  | .pair x y => weight x + weight y

theorem mass_over (x : Bundle) (K : List Kind) :
    mass (x.over K) = x.weight + mass K := by
  induction x generalizing K with
  | one n => rw [over,mass,args_reg,weight]
  | pair x y u v => rw [over,u,v,weight,Nat.add_assoc]

theorem weight_table (x : Bundle) (n : Nat) : (x.table n).weight = (n+1)*x.weight := by
  induction n with
  | zero => rw [table,Nat.one_mul]
  | succ n ih => rw [table,weight,ih,Nat.succ_mul (n+1),Nat.add_comm]

theorem weight_strip (x : Bundle) (n : Nat) :
    (strip x n).weight + 1 = 2^n + x.weight := by
  induction n with
  | zero => rw [strip,Nat.pow_zero,Nat.add_comm]
  | succ n ih => rw [strip,weight,weight,Nat.pow_succ];omega

theorem weight_rest (j : Nat) : (rest j).weight = j+1 := by
  induction j with
  | zero => rfl
  | succ j ih =>
    change 1+(rest j).weight = _
    omega

theorem weight_panel (a j : Nat) : (Panel a j).weight = 4*2^a+j := by
  have u := weight_strip (rest j) (a+1)
  rw [weight_rest,Nat.pow_succ] at u
  have v := weight_strip Ground a
  rw [show Ground.weight = 1 from rfl] at v
  unfold Panel Live Row
  rw [weight,weight]
  omega

end Bundle

end TLCA12.Offset.Pattern.Parameter.Motion
