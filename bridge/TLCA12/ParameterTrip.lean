import TLCA12.ParameterPlayback

/-! Preserve stopping and the two cost estimates when
the stage at the preceding time is added. -/
namespace TLCA12.Offset.Pattern.Parameter.Motion
open TLCA12.Cost FomegaCollapse Spine Scheme SpanTest Mismatch Mismatch.Selector Compact
variable {V W Z K : List Kind} {i j k : Kind}
variable {a b h jn n m p q r u L : Nat}

namespace Stage
variable {j : Nat} {X : Stage V (a+1) j} {t : KSub V V}
variable {Y : Stage W a (j+1)} {T : KSub W W}

theorem offer_front (e : X.Paced q L t) (m : Nat) (r : p < L) :
    (Live a (j+1)).fits q (layer q (frontBill q m))
      ((Live a (j+1)).sub (X.offer L p 0).1 (after t m)) := by
  unfold offer
  rw [delay_sub]
  exact delay_price (e.fronts m _ (Nat.lt_of_le_of_lt (Nat.min_le_left _ _) r))

theorem offer_total (e : X.Paced q L t) (l : j ≤ q) (m : Nat) (r : p < L) :
    (Panel a (j+1)).fits q (layer q (sideBill q m))
      ((Panel a (j+1)).sub (X.offer L p 0) (after t m)) := by
  have u : layer q (frontBill q m) ≤ layer q (sideBill q m) := by
    have : frontBill q m ≤ sideBill q m := reading_ge _ _
    unfold layer
    omega
  have v (d : Bool) : (Row a).fits q (layer q (sideBill q m))
      ((Row a).sub (peel d a (X.atEnd L p d)) (after t m)) := by
    rw [peel_sub]
    exact peel_price d (e.ends l m r d)
  exact ⟨Bundle.raise (offer_front e m r) u,v false,v true⟩

theorem previous_paced (e : X.Paced q L t) (l : j ≤ q)
    (o : Y.Small q 1 L)
    (w : (Panel a (j+1)).Follows (fun p => X.offer L p 0) t Y.sheet T L) :
    Y.Paced q L T := by
  obtain ⟨ι,k⟩ := w.written
  refine ⟨w.stops _ e.stop,?_,?_,?_⟩
  · intro m
    cases m with
    | zero => exact fun ⦃_⦄ _ => side_low _ _
    | succ m => exact w.cheap m q _ _ (e.sizes _) (fun _ r => offer_total e l m r) (side_step _ _)
  · intro m p r
    cases m with
    | zero =>
      rw [after_zero,bundle_id]
      exact Bundle.raise (front_ok o r) (front_low _ _)
    | succ m =>
      have b := congrArg Prod.fst (k m p r)
      change (Live a (j+1)).sub (Y.front p) (after T (m+1)) = _ at b
      rw [b]
      exact Bundle.fits_ren (Bundle.close_price (offer_front e m r)) ι
  · intro m p r d
    have b : (Panel a (j+1)).fits q (sideBill q m)
        ((Panel a (j+1)).sub (Y.sheet p) (after T m)) := by
      cases m with
      | zero =>
        rw [after_zero,bundle_id]
        exact Bundle.raise (o p r) (side_low _ _)
      | succ m =>
        rw [k m p r]
        exact Bundle.fits_ren (Bundle.raise (Bundle.close_price (offer_total e l m r))
          (side_step _ _)) ι
    cases d
    · exact b.2.1
    · exact b.2.2

end Stage

end TLCA12.Offset.Pattern.Parameter.Motion
