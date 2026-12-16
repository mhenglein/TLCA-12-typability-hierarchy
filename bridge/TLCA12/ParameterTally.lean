import TLCA12.ParameterOutlay

/-! The width saving appears once in the data and twice on the
last line as a size penalty. -/
namespace TLCA12.Offset.Pattern.Parameter.Charge
open TLCA12.Cost FomegaCollapse Spine Scheme SpanTest Raw
variable {K V W : List Kind} {i j k : Kind} {s t : KSub K K} {D : List (Ty K)}
open Compact
variable {n r m p : Nat} {f : Nat → Ty K}

abbrev initial (n : Nat) (f : Nat → Ty K) (s : KSub K K) := ((lhs n).read f).sub s
abbrev finalTy (n : Nat) (f : Nat → Ty K) := (rhs n).read f

def Bill (n r : Nat) (f : Nat → Ty K) (s : KSub K K) (p : Nat) :=
  Bounded r K ∧ (∀ i, (f i).Fits r) ∧ KSub.Fits r s ∧
    Written r [initial n f s] (.var 0) (finalTy n f) p

def total (n : Nat) (f : Nat → Ty K) (s : KSub K K) (p : Nat) :=
  dataSize n f s KSub.identity + p

theorem Bill.use (u : Bill n r f s p) : Raw.Request n r f s :=
  ⟨u.1,u.2.1,u.2.2.1,writable.mpr ⟨_,u.2.2.2⟩⟩

theorem floor (hn : 0 < n) (hr : r ≤ 2) (u : Bill n r f s p) :
    6*2^n + 5 + 2*header K + 2*K.length ≤ total n f s p + n := by
  obtain ⟨a,_,b,c⟩ := Raw.lower hn hr u.use
  have l := final_line u.2.2.2
  have i := image_floor (actual hn u.use)
  unfold total initial finalTy at *
  rw [data]
  omega

theorem penalty (hn : 0 < n) (hr : r ≤ 2) (u : Bill n r f s p) (w : K.length < 2^n) :
    12*2^n + 9 ≤ total n f s p + n + 2*K.length := by
  have v := actual hn u.use
  have a := (Form.read.ok u.2.1 (lhs n)).mono hr
  have b := ((Form.read.ok u.2.1 (lhs n)).sub u.2.2.1).mono hr
  have c := (Form.read.ok u.2.1 (rhs n)).mono hr
  have x := fixed_tariff v (.refl _) a
  have y := moved_tariff v v b
  have z := moved_tariff v (.refl _) c
  rw [left_size] at x
  have e := wider v w
  have l := final_line u.2.2.2
  have i := image_floor v
  unfold total initial finalTy at *
  rw [data]
  omega

theorem optimum (hn : 0 < n) (hr : r ≤ 2) (u : Bill n r f s p) :
    10*2^n + 5 ≤ total n f s p + n := by
  by_cases w : K.length < 2^n
  · have := penalty hn hr u w
    omega
  · have := floor hn hr u
    have z : K.length ≤ header K := context_size K
    omega

theorem cost_lower (hn : 0 < n) (hr : r ≤ 2) (u : Raw.CostAt n r m) :
    10*2^n + 5 ≤ m + n := by
  obtain ⟨V,g,t,a,b,z,h,y,e⟩ := u
  have q : Bill n r g t a := ⟨b,z,h,y⟩
  exact Nat.le_trans (optimum hn hr q) (Nat.add_le_add_right e _)

end TLCA12.Offset.Pattern.Parameter.Charge
