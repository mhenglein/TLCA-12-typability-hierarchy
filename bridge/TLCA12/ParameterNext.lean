import TLCA12.ParameterPhases

/-! Each new panel takes its two images from adjacent phases of the
next stage. The otherwise unused left-hand array is clipped to the last
available active phase. -/
namespace TLCA12.Offset.Pattern.Parameter.Motion
open TLCA12.Cost FomegaCollapse Spine Scheme SpanTest Mismatch Mismatch.Selector Compact
variable {V W Z K : List Kind} {i j k : Kind}
variable {a b h jn n m p q r u L : Nat}

namespace Stage
variable {j c : Nat} (X : Stage V (a+1) j)

def offer (L p b : Nat) : (Panel a (j+1)).Val V :=
  (delay a j (X.front (min p (a+1)+b)),
   peel false a (X.atEnd L (p+b) false),
   peel true a (X.atEnd L (p+b) true))

variable {X : Stage V (a+1) j} {s t : KSub V V}

theorem offer_ok (e : X.Small h c L) (m : j ≤ h) (r : a+2 < L)
    (l : p < L) (u : b ≤ 1) :
    (Panel a (j+1)).fits h (layer h (reading h c)) (X.offer L p b) := by
  have z := Bundle.raise (front_ok e (by omega : min p (a+1)+b < L)) (reading_ge h c)
  have w (d : Bool) := end_ok e m (by omega) (by omega : p+b ≤ L) d
  exact ⟨delay_price z,peel_price false (w false),peel_price true (w true)⟩

theorem offer_square (e : X.Flow L s t) (l : p < L) :
    (Panel a (j+1)).near ((Panel a (j+1)).sub (X.offer L p 1) t)
      ((Panel a (j+1)).sub (X.offer L p 0) s) := by
  apply Bundle.symm
  have v (d : Bool) : (Row a).near
      ((Row a).sub (peel d a (X.atEnd L p d)) s)
      ((Row a).sub (peel d a (X.atEnd L (p+1) d)) t) := by
    rw [peel_sub,peel_sub]
    exact peel_near _ (e.faces _ l d)
  refine ⟨?_,v false,v true⟩
  change (Live a (j+1)).near
    ((Live a (j+1)).sub (delay a j (X.front (min p (a+1)))) s)
    ((Live a (j+1)).sub (delay a j (X.front (min p (a+1)+1))) t)
  rw [delay_sub,delay_sub]
  exact delay_near (e.letters _ (Nat.min_le_right _ _))

end Stage

end TLCA12.Offset.Pattern.Parameter.Motion
