import TLCA12.ParameterAllocate

/-! An array refers only to the next array. A side row may also
use the more expensive reading of such an array. Both bounds grow by
a factor of two per raw substitution, up to an additive term. -/
namespace TLCA12.Offset.Pattern.Parameter.Motion
open TLCA12.Cost FomegaCollapse Spine Scheme SpanTest Mismatch Mismatch.Selector Compact
variable {V W Z K : List Kind} {i j k : Kind}
variable {a b h jn n m p q r u L : Nat}

def frontBill (q : Nat) : Nat → Nat
  | 0 => bound q
  | n+1 => layer q (frontBill q n) + 8*q

def sideBill (q n : Nat) := reading q (frontBill q n)

theorem front_low (q n : Nat) : 1 ≤ frontBill q n := by
  cases n with
  | zero => rw [frontBill,bound];omega
  | succ n => rw [frontBill,layer];omega

theorem side_low (q n : Nat) : 1 ≤ sideBill q n :=
  Nat.le_trans (front_low _ _) (reading_ge _ _)

theorem side_step (q n : Nat) :
    layer q (sideBill q n) + 8*q ≤ sideBill q (n+1) := by
  have e : sideBill q (n+1) = layer q (sideBill q n) + 8*q + (18*q*q+24*q+11) := by
    unfold sideBill
    rw [frontBill]
    unfold reading layer
    grind
  rw [e]
  exact Nat.le_add_right _ _

theorem front_power (q n : Nat) :
    frontBill q n + (18*q+13) = (24*q+14)*2^n := by
  induction n with
  | zero => rw [frontBill,bound,Nat.pow_zero,Nat.mul_one];omega
  | succ n ih => rw [frontBill,layer,Nat.pow_succ,← Nat.mul_assoc,← ih];omega

theorem side_power (l : q+1 ≤ n) (b : Nat) :
    sideBill q b ≤ 32*(n+1)^2*2^b := by
  have v : frontBill q b + 1 ≤ 24*(n+1)*2^b :=
    Nat.le_trans (by omega : frontBill q b + 1 ≤ frontBill q b + (18*q+13))
      (Nat.le_trans (Nat.le_of_eq (front_power q b)) (Nat.mul_le_mul_right _ (by omega)))
  have u := Nat.mul_le_mul (show q+2 ≤ n+1 by omega) v
  have h : 6*q ≤ 6*(n+1)^2*2^b := by
    have r := Nat.pow_le_pow_right (Nat.succ_pos n) (by decide : 1 ≤ 2)
    rw [Nat.pow_one] at r
    exact Nat.le_trans (Nat.mul_le_mul_left 6 (Nat.le_trans (by omega : q ≤ n.succ) r))
      (Nat.le_mul_of_pos_right _ (by exact Nat.two_pow_pos _))
  unfold sideBill reading
  exact Nat.le_trans (Nat.add_le_add u h) (by
    have e : (n+1)*(24*(n+1)*2^b) + 6*(n+1)^2*2^b =
        30*(n+1)^2*2^b := by grind
    rw [e]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide)))

end TLCA12.Offset.Pattern.Parameter.Motion
