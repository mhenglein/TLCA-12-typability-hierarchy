import TLCA12.ParameterOpenSquare

/-! Look up the newly introduced parameters under either action. -/
namespace TLCA12.Offset.Pattern.Parameter.Motion
open TLCA12.Cost FomegaCollapse Spine Scheme SpanTest Mismatch Mismatch.Selector Compact
variable {V W Z K : List Kind} {i j k : Kind}
variable {a b h jn n m p q r u L : Nat}

namespace Bundle

theorem weakened (x : Bundle) (z : x.Val V) (s : KSub V W) (r : KRen W Z) :
    x.sub z (fun ⦃_⦄ y => (s y).ren r) = x.sub (x.sub z s) (KRen.toSub r) := by
  induction x with
  | one a =>
    change Con.sub (fun ⦃_⦄ y => (s y).ren r) z = Con.sub (KRen.toSub r) (Con.sub s z)
    erw [← Con.ren_eq_sub,Con.sub_ren]
  | pair x y u v => exact pair_eq (u _) (v _)

theorem images (x : Bundle) (f : x.Val V) (s : KSub V V) :
    x.near (x.sub (x.vars V) (x.enlarge f s)) (x.sub f (KRen.toSub x.skip)) := by
  unfold enlarge load
  rw [weakened,lookup]
  exact stable (close_near _ _) _

end Bundle

end TLCA12.Offset.Pattern.Parameter.Motion
