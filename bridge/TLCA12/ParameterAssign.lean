import TLCA12.ParameterSlots

/-! Reserve only variables of the required arities. Substitution
places all new images back in the preceding context. -/
namespace TLCA12.Offset.Pattern.Parameter.Motion
open TLCA12.Cost FomegaCollapse Spine Scheme SpanTest Mismatch Mismatch.Selector Compact
variable {V W Z K : List Kind} {i j k : Kind}
variable {a b h jn n m p q r u L : Nat}

namespace Bundle
variable {x : Bundle} {c : Nat}

theorem fits_ren {f : x.Val V} (o : x.fits q c f) (r : KRen V W) :
    x.fits q c (x.sub f (KRen.toSub r)) := by
  induction x with
  | one a =>
    change a ≤ q ∧ (Con.sub (KRen.toSub r) f).Fits 2 ∧ size (Con.sub (KRen.toSub r) f) ≤ c
    erw [← Con.ren_eq_sub,size_ren]
    exact ⟨o.1,o.2.1.ren _,o.2.2⟩
  | pair a b u v => exact ⟨u o.1,v o.2⟩

theorem vars_fits (x : Bundle) (V : List Kind) {f : x.Val W} (o : x.fits q c f) :
    x.fits q 1 (x.vars V) := by
  induction x generalizing V with
  | one a => exact ⟨o.1,bank_low a (Nat.zero_le _),Nat.le_refl _⟩
  | pair x y u v => exact ⟨u _ o.1,fits_ren (v _ o.2) _⟩

theorem over_all {f : x.Val W} (o : x.fits q c f) {P : Kind → Prop}
    (prev : ∀ k ∈ V, P k) (more : ∀ i ≤ q, P (Reg i)) :
    ∀ k ∈ x.over V, P k := by
  induction x generalizing V with
  | one a =>
    intro k e
    rcases List.mem_cons.mp e with rfl|b
    · exact more a o.1
    · exact prev _ b
  | pair x y u v => exact u o.1 (v o.2 prev)

def close : (x : Bundle) → Val x V → Val x V
  | .one n, f => sat n f
  | .pair x y, f => (x.close f.1,y.close f.2)

theorem close_near (x : Bundle) (f : x.Val V) : x.near (x.close f) f := by
  induction x with
  | one n => exact sat_test _
  | pair x y u v => exact ⟨u _,v _⟩

def load (x : Bundle) (f : x.Val V) (s : KSub W V) : KSub (x.over W) V :=
  x.assign (x.close f) s

theorem load_ok {f : x.Val V} (o : x.fits q c f) {s : KSub W V}
    (b : KSub.Fits 2 s) : KSub.Fits 2 (x.load f s) := by
  induction x generalizing W with
  | one a =>
    intro i z h
    cases z with
    | top => exact sat_ok o.2.1
    | old z => exact b _ h
  | pair x y u v => exact u o.1 (v o.2 b)

variable {e : Nat}

theorem close_price {f : x.Val V} (o : x.fits q c f) :
    x.fits q (c + 8*q) (x.close f) := by
  induction x with
  | one a =>
    refine ⟨o.1,sat_ok o.2.1,?_⟩
    change size (sat a f) ≤ _
    erw [sat_size]
    exact Nat.add_le_add o.2.2 (Nat.mul_le_mul_left 8 o.1)
  | pair a b l r => exact ⟨l o.1,r o.2⟩

theorem load_price {f : x.Val V} (o : x.fits q c f) {u : KSub W V}
    (v : ∀ ⦃i⦄ (z : KVar W i), size (u z) ≤ e) (l : c + 8*q ≤ e) :
    ∀ ⦃i⦄ (z : KVar (x.over W) i), size (x.load f u z) ≤ e := by
  induction x generalizing W with
  | one a =>
    intro i z
    cases z
    · exact Nat.le_trans (close_price o).2.2 l
    · exact v _
  | pair a b y z => exact y o.1 (z o.2 v)

end Bundle

end TLCA12.Offset.Pattern.Parameter.Motion
