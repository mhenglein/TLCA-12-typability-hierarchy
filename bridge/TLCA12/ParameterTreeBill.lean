import TLCA12.ParameterStrictTest

/-! An explicit bound for the raw selector tree. Each stored leaf
pays its own content once. Empty subtrees use a single closed value. -/
namespace TLCA12.Offset.Pattern.Parameter.Packing
open TLCA12.Cost FomegaCollapse Spine Scheme SpanTest Mismatch Mismatch.Selector
variable {V W Z K : List Kind} {i j k : Kind}
variable {a b h jn n m p q r u L : Nat}
open Compact Motion Sight

variable {c : Nat}

theorem blank_size (V : List Kind) (n : Nat) : size (blank V (Reg n)) = 6*n+3 := by
  induction n generalizing V with
  | zero => rfl
  | succ n ih =>
    change 5 + size (blank (Flag::V) (Reg n)) + 1 = _
    rw [ih]
    omega

theorem Prefix.write_size (D : Prefix K n) {s : KSub K V} (l : MaxImage c s) :
    size (D.write s) ≤ D.list.length*c + D.forks*(16*n+12) + (6*n+3) := by
  induction D with
  | vacant => rw [write,blank_size];exact Nat.le_add_left _ _
  | leaf x =>
    rw [write,list,List.length_cons,List.length_nil,Nat.one_mul]
    exact Nat.le_trans (l x) (by omega)
  | @join a x y u v =>
    have l := Nat.mul_le_mul_left (x.forks + y.forks)
      (show 16*a+12 ≤ 16*(a+1)+12 by omega)
    rw [write,select_size,list,List.length_append,Nat.add_mul,forks,Nat.succ_mul (x.forks+y.forks)]
    rw [Nat.add_mul] at l
    omega

namespace Table
variable (D : Table K n)

theorem encoding : MaxImage (6*n+1) D.encode := by
  intro i x
  have u := (D.path ⟨_,x⟩).size_le (reg n)
  rw [reg,size,Nat.add_comm] at u
  exact u

theorem entry {s : KSub K K} (l : MaxImage c s) :
    MaxImage (c*(6*n+1)) (D.fill s) :=
  fun ⦃_⦄ x => Nat.le_trans (spend _ D.encoding (Nat.succ_pos _))
    (Nat.mul_le_mul_right _ (l x))

def price (n k c : Nat) := k*(c*(6*n+1)) + n*k*(16*n+12) + (6*n+3) + 8*n

theorem entire {s : KSub K K} (l : MaxImage c s) :
    MaxImage (price n K.length c) (D.send s) := by
  intro i x
  cases x with
  | top =>
    rw [send,sat_size]
    have e := D.tree.write_size (D.entry l)
    have v := D.rows.length_eq
    rw [slots_length] at v
    rw [← v] at e
    exact Nat.add_le_add_right (Nat.le_trans e (Nat.add_le_add_right
      (Nat.add_le_add_left (Nat.mul_le_mul_right _ D.narrow) _) _)) _
  | old x => cases x

end Table

end TLCA12.Offset.Pattern.Parameter.Packing
