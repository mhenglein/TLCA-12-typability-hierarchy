import TLCA12.ParameterIncrement

/-! Compare readings only on complete binary addresses. The
increment need not agree on arbitrary selector arguments. -/
namespace TLCA12.Offset.Pattern.Parameter.Linear
open TLCA12.Cost FomegaCollapse Scheme SpanTest Mismatch Mismatch.Selector Compact Arity
variable {V W : List Kind} {i j : Kind} {n r : Nat}

theorem idle (f : Con V (Reg n)) :
    (tree n (advance n f (bit V false))).Conv (tree n f) := by
  induction n with
  | zero => exact fstC _ _
  | succ n ih =>
    have both (b : Bool) :
        (tree n (part (advance (n+1) f (bit V false)) b)).Conv (tree n (part f b)) := by
      apply Con.Conv.trans (tree_test (fromConv (advance_part f false b)))
      cases b <;> exact ih _
    exact (tree_split _).trans ((Con.Conv.arr (both false) (both true)).trans (tree_split f).symm)

theorem next_tree (f : Con V (Reg n)) :
    (tree n (advance n f (bit V true))).Conv ((rhs n).read (fill n f)) := by
  induction n with
  | zero => exact sndC _ _
  | succ n ih =>
    rw [rhs,Form.read,Form.read,(sections f).2,Compact.fill,ite_eq_left rfl]
    exact (tree_split _).trans
      (.arr ((tree_test (fromConv (advance_part f true false))).trans (idle _))
        ((tree_test (fromConv (advance_part f true true))).trans (ih _)))

def shift (n : Nat) := only (advance n (reg n) (bit _ true))

theorem correct (n : Nat) :
    (((lhs n).read (Compact.code n)).sub (shift n)).Conv ((rhs n).read (Compact.code n)) := by
  rw [← read_sub]
  have h : (fun x => (Compact.code n x).sub (shift n)) =
      fill n (advance n (reg n) (bit _ true)) := funext (fill_sub (reg n) (shift n))
  rw [h]
  exact (read_left _).trans (next_tree _)

theorem shift_ok (n : Nat) : KSub.Fits 2 (shift n) :=
  only_ok (advance_ok (reg_ok n) (bit_fits _ (by decide) _))

theorem shift_three (n : Nat) : KSub.Fits 3 (shift n) :=
  only_ok ((advance_ok (reg_ok n) (bit_fits _ (by decide) _)).mono (by decide))

theorem input_ok (n : Nat) :
    (((lhs n).read (Compact.code n)).sub (shift n)).Fits 3 :=
  (Form.read.ok (code_ok n) _).sub (shift_three n)

end TLCA12.Offset.Pattern.Parameter.Linear
