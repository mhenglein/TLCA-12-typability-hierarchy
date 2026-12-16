import TLCA12.ParameterAbbreviate

/-! One extra high application emits a whole block of up to b
address bits. The cost bound is uniform in all later substitutions. -/
namespace TLCA12.Offset.Pattern.Parameter.Reuse
open TLCA12.Cost FomegaCollapse Spine Scheme SpanTest Mismatch Mismatch.Selector Raw Compact
variable {K V W : List Kind} {i j k : Kind} {s t : KSub K K}
variable {n p q b h m : Nat} {f : Nat → Ty K}

def emit (V : List Kind) (p : Nat) : Con V (.arr (Reg p) .star) :=
  .lam (spread p (.var .top))

theorem emit_ok (V : List Kind) (p : Nat) : (emit V p).Fits 3 := by
  have a := reg_ok p
  have q : (Reg p).order ≤ 2 := a
  exact ⟨Nat.max_le.mpr ⟨Nat.succ_le_succ q,Nat.zero_le _⟩,
    spread_ok (reg_ok_bound p)⟩

theorem emit_sub (x : Con V (Reg p)) (r : KSub V W) :
    ((emit V p).ap x).sub r = (emit W p).ap (x.sub r) := by
  rw [emit,Con.sub,Con.sub,spread_sub]
  rfl

theorem emit_size (x : Con V (Reg p)) :
    size ((emit V p).ap x) = (6*p+2)*2^p + 6*p+2 + size x := by
  have z := spread_size (Con.var (KVar.top (V := V) (k := Reg p)))
  rw [size] at z
  rw [emit,size,size,header_size]
  rw [show 6*p+2 = 1 + 6*p + 1 by omega]
  omega

theorem emit_conv (x : Con V (Reg p)) :
    ((emit V p).ap x).Conv (spread p x) := by
  apply Con.Conv.trans (.beta _ _)
  rw [Con.openAt,spread_sub]
  exact .refl _

theorem emit_uses (x : Con V (Reg p)) :
    uses ((emit V p).ap x) ≤ uses x + 1 := by
  rw [uses,emit,uses,spread_zero (a := .var .top) rfl]
  split <;> omega

theorem more (w : Builds q h b) (l : p ≤ b) : Builds (q+p) (h+1) b := by
  intro V a e z
  obtain ⟨x,o,u,y,d⟩ := prepare w p a e z
  refine ⟨(emit V p).ap x,⟨emit_ok _ _,o⟩,Nat.le_trans (emit_uses x)
    (Nat.succ_le_succ u),(emit_conv x).trans y,?_⟩
  intro W r
  rw [emit_sub,emit_size]
  have c := d r
  have i := Nat.mul_le_mul_left (6*p+2) (Nat.pow_le_pow_right (by decide : 0 < 2) l)
  have j := Nat.le_mul_of_pos_right (12*p+2) (Nat.pow_pos (by decide : 0 < 2) (n := b))
  have k : size (a.sub r) + 20*(q+p) + 4*(h+1) + 1 =
      size (a.sub r) + 20*q + 4*h + 1 + 2*p + (6*p+2) + (12*p+2) := by omega
  rw [k,Nat.add_mul _ (12*p+2),Nat.add_mul _ (6*p+2) (2^b)]
  omega

theorem blocks (l : n ≤ (h+1)*b) : Builds n h b := by
  induction h generalizing n with
  | zero => exact base (by simpa using l)
  | succ h ih =>
    rw [Nat.succ_mul] at l
    have y : n - min b n ≤ (h+1)*b := by omega
    have c := more (ih y) (Nat.min_le_left b n)
    rwa [Nat.sub_add_cancel (Nat.min_le_right b n)] at c

end TLCA12.Offset.Pattern.Parameter.Reuse
