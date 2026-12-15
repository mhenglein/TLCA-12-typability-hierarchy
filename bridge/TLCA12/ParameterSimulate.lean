import TLCA12.ParameterPrefixMap

/-! For register contexts, pointwise projection suffices throughout
the order-two syntax. Reading reflects as well as preserves proper equations. -/
namespace TLCA12.Offset.Pattern.Parameter.Packing
open TLCA12.Cost FomegaCollapse Spine Scheme SpanTest Mismatch Mismatch.Selector
variable {V W Z K : List Kind} {i j k : Kind}
variable {a b h jn n m p q r u L : Nat}
open Compact Motion Sight

namespace Table
variable (D : Table K n) {s t : KSub K K}

noncomputable def path (x : Slot K) : Access D.tree x :=
  Classical.choice (Access.exists_of_mem (D.rows.subset (slots_all x)))

noncomputable def encode : KSub K (ctx n) :=
  fun ⦃_⦄ x => (D.path ⟨_,x⟩).get (reg n)

def decode : KSub (ctx n) K
  | _, .top => D.tree.write KSub.identity
  | _, .old x => nomatch x

noncomputable def fill (s : KSub K K) : KSub K (ctx n) :=
  fun ⦃_⦄ x => (s x).sub D.encode

noncomputable def send (s : KSub K K) : KSub (ctx n) (ctx n)
  | _, .top => sat n (D.tree.write (D.fill s))
  | _, .old x => nomatch x

theorem encode_ok : KSub.Fits 2 D.encode :=
  fun ⦃_⦄ x _ => (D.path ⟨_,x⟩).ok (bank_low _ (Nat.zero_le _))

theorem fill_ok (o : KSub.Fits 2 s) : KSub.Fits 2 (D.fill s) :=
  fun ⦃_⦄ x l => (o x l).sub D.encode_ok

theorem send_ok (o : KSub.Fits 2 s) : KSub.Fits 2 (D.send s) := by
  intro i x _
  cases x with
  | top => exact sat_ok (D.tree.write_ok (D.fill_ok o))
  | old x => cases x

theorem recover {A : Ty K} (o : A.Fits 2) : ((A.sub D.encode).sub D.decode).Conv A := by
  rw [Con.sub_sub]
  have e : Same 2 (fun ⦃_⦄ x => (D.encode x).sub D.decode) KSub.identity := by
    apply D.regs.good.same
    intro j x
    change Test _ (((D.path ⟨j,x⟩).get (reg n)).sub D.decode) (.var x)
    rw [Access.sub]
    exact (D.path ⟨_,x⟩).sound _ KSub.identity (fromConv (.refl _))
  have u := e.observe _ o
  rwa [Con.sub_id] at u

theorem reflect {A B : Ty K} (o : A.Fits 2) (p : B.Fits 2) :
    (A.sub D.encode).Conv (B.sub D.encode) ↔ A.Conv B :=
  ⟨fun h => (D.recover o).symm.trans ((h.sub D.decode).trans (D.recover p)),fun h => h.sub _⟩

theorem simulate (s : KSub K K) {A : Con K i} (o : A.Fits 2) :
    Test _ ((A.sub D.encode).sub (D.send s)) ((A.sub s).sub D.encode) := by
  rw [Con.sub_sub,Con.sub_sub]
  have e : Same 2 (fun ⦃_⦄ x => (D.encode x).sub (D.send s)) (D.fill s) := by
    apply D.regs.good.same
    intro j x
    change Test _ (((D.path ⟨j,x⟩).get (reg n)).sub (D.send s)) (D.fill s x)
    rw [Access.sub]
    exact (D.path ⟨_,x⟩).sound _ (D.fill s) (sat_test _)
  exact (e.all o).test

end Table

end TLCA12.Offset.Pattern.Parameter.Packing
