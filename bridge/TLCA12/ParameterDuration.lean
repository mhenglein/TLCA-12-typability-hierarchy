import TLCA12.ParameterTimeline

/-! The extension remembers enough information to charge a block
of right steps and to stop it on all entries, including unused entries. -/
namespace TLCA12.Offset.Pattern.Parameter.Motion
open TLCA12.Cost FomegaCollapse Spine Scheme SpanTest Mismatch Mismatch.Selector Compact
variable {V W Z K : List Kind} {i j k : Kind}
variable {a b h jn n m p q r u L : Nat}

namespace Bundle

structure Follows (x : Bundle) (g : Nat → x.Val V) (t : KSub V V)
    (z : Nat → x.Val W) (T : KSub W W) (L : Nat) : Prop where
  stops : ∀ m, Stops t m → Stops T (m+1)
  cheap : ∀ m q c e, Cheap (after t (m+1)) e →
    (∀ p < L, x.fits q c (x.sub (g p) (after t m))) → c + 8*q ≤ e →
    Cheap (after T (m+1)) e
  written : ∃ ι : KRen V W, ∀ m, ∀ p < L,
    x.sub (z p) (after T (m+1)) =
      x.sub (x.close (x.sub (g p) (after t m))) (KRen.toSub ι)

theorem follows (x : Bundle) (n : Nat) (g : Nat → x.Val V) (t : KSub V V) :
    x.Follows g t (x.takeAt n ((x.table n).vars V))
      ((x.table n).enlarge (x.collect n g) t) (n+1) := by
  refine ⟨fun _ w => enlarge_stops w _,?_,(x.table n).skip,?_⟩
  · intro m q c e v h l
    rw [enlarge_after,collect_sub]
    exact enlarge_price (collect_ok (fun i b => h _ (by omega : i < n+1))) v l
  · intro m p r
    rw [enlarge_after,collect_sub]
    apply located (g := fun i =>
      x.sub (x.close (x.sub (g i) (after t m))) (KRen.toSub (x.table n).skip)) _ (by omega)
    unfold enlarge load
    rw [weakened,lookup,close_collect,collect_sub]

end Bundle

end TLCA12.Offset.Pattern.Parameter.Motion
