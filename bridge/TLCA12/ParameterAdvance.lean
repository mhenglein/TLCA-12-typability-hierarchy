import TLCA12.ParameterMoment

/-! The first step of a newly assigned variable refers only to old
positions. All later steps take place entirely in the smaller context. -/
namespace TLCA12.Offset.Pattern.Parameter.Motion
open TLCA12.Cost FomegaCollapse Spine Scheme SpanTest Mismatch Mismatch.Selector Compact
variable {V W Z K : List Kind} {i j k : Kind}
variable {a b h jn n m p q r u L : Nat}

namespace Bundle
variable {x : Bundle} {s t : KSub V V}

theorem load_sub (x : Bundle) (f : x.Val V) (u : KSub W V)
    (v : KSub V Z) (y : KVar (x.over W) i) :
    (x.load f u y).sub v = x.load (x.sub f v) (fun ⦃_⦄ z => (u z).sub v) y := by
  induction x generalizing W i with
  | one a =>
    cases y
    · exact sat_sub _ _
    · rfl
  | pair a b l r =>
    change (a.load f.1 (b.load f.2 u) y).sub v =
      a.load (a.sub f.1 v) (b.load (b.sub f.2 v) (fun ⦃_⦄ z => (u z).sub v)) y
    erw [l]
    have e : (fun ⦃k⦄ (z : KVar (b.over W) k) => (b.load f.2 u z).sub v) =
        b.load (b.sub f.2 v) (fun ⦃_⦄ z => (u z).sub v) := by
      funext k z
      exact r _ _ _
    erw [e]

theorem over_iter (x : Bundle) (f : x.Val V) (t : KSub V V) (z : Con V i) (m : Nat) :
    iterate (x.enlarge f t) m (z.ren x.skip) = (iterate t m z).ren x.skip := by
  induction m with
  | zero => rfl
  | succ m ih => rw [iterate_succ,ih,over_sub];rfl

theorem enlarge_after (x : Bundle) (f : x.Val V) (t : KSub V V) (m : Nat) :
    after (x.enlarge f t) (m+1) = x.enlarge (x.sub f (after t m)) (after t (m+1)) := by
  funext i y
  rw [after_succ,sub_after]
  change iterate (x.enlarge f t) m ((x.load f t y).ren x.skip) =
    (x.load (x.sub f (after t m)) (after t (m+1)) y).ren x.skip
  rw [over_iter,← sub_after,load_sub]
  have e : (fun ⦃k⦄ (z : KVar V k) => (t z).sub (after t m)) = after t (m+1) := by
    funext k z
    exact (after_succ t m z).symm
  rw [e]

theorem enlarge_stops (o : Stops t n) (f : x.Val V) : Stops (x.enlarge f t) (n+1) := by
  unfold Stops at *
  have h : after t (n+1+1) = after t (n+1) := by
    funext k z
    rw [after_succ,o,← after_succ t n,o]
  rw [enlarge_after,enlarge_after,h,o]

end Bundle

end TLCA12.Offset.Pattern.Parameter.Motion
