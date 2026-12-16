import TLCA12.ParameterNext

/-! On a new stage each outgoing edge agrees with one collapsed
face in the preceding context, even at the two ends. -/
namespace TLCA12.Offset.Pattern.Parameter.Motion
open TLCA12.Cost FomegaCollapse Spine Scheme SpanTest Mismatch Mismatch.Selector Compact
variable {V W Z K : List Kind} {i j k : Kind}
variable {a b h jn n m p q r u L : Nat}

namespace Stage
variable {j : Nat} {X : Stage V (a+1) j} {Y : Stage W a (j+1)}
variable {s t : KSub W W} {ρ : KSub V W}

def Takes (Y : Stage W a (j+1)) (s : KSub W W) (X : Stage V (a+1) j)
    (ρ : KSub V W) (L b : Nat) :=
  ∀ p < L, (Panel a (j+1)).near
    ((Panel a (j+1)).sub (Y.sheet p) s)
    ((Panel a (j+1)).sub (X.offer L p b) ρ)

theorem active (u : Y.Takes s X ρ L b) (r : a+2 < L) (l : p ≤ a+1) :
    (Live a (j+1)).near ((Live a (j+1)).sub (Y.front p) s)
      ((Live a (j+1)).sub (delay a j (X.front (p+b))) ρ) := by
  have h := (u p (by omega)).1
  change (Live a (j+1)).near _
    ((Live a (j+1)).sub (delay a j (X.front (min p (a+1)+b))) ρ) at h
  rwa [Nat.min_eq_left l] at h

theorem live_edge (u : Y.Takes s X ρ L b) (r : a+2 < L) (l : p ≤ a+1)
    (c d : Bool) :
    (Row a).near ((Row a).sub (view a (j+1) c d (Y.front p)) s)
      ((Row a).sub (peel d a (view (a+1) j c d (X.front (p+b)))) ρ) := by
  apply Bundle.trans _ (Bundle.stable (view_delay c d a j (X.front (p+b))) ρ)
  rw [view_sub,view_sub]
  exact view_near _ _ (active u r l)

theorem edge (u : Y.Takes s X ρ L b) (r : a+2 < L)
    (one : b ≤ 1) (l : p+b ≤ L) (d : Bool) :
    (Row a).near ((Row a).sub (Y.atEnd L p d) s)
      ((Row a).sub (peel d a (X.atEnd L (p+b) d)) ρ) := by
  by_cases e : p = L
  · have b0 : b = 0 := by omega
    subst b
    rw [Nat.add_zero p,atEnd,atEnd,ite_eq_left e,ite_eq_left e]
    exact live_edge u r (Nat.zero_le _) _ _
  by_cases f : p ≤ a+1
  · rw [atEnd,ite_eq_right e,ite_eq_left f,atEnd,ite_eq_right (by omega : p+b ≠ L),
      ite_eq_left (by omega : p+b ≤ a+1+1)]
    exact live_edge u r f _ _
  rw [atEnd,ite_eq_right e,ite_eq_right f]
  have h := (u p (by omega)).2
  cases d
  · exact h.1
  · exact h.2

theorem next_flow (u : Y.Takes s X ρ L 1) (v : Y.Takes t X ρ L 0) (r : a+2 < L) :
    Y.Flow L s t := by
  constructor
  · intro p z
    exact Bundle.trans (active u r (by omega : p ≤ a+1))
      (Bundle.symm (active v r (by omega : p+1 ≤ a+1)))
  · intro p z d
    exact Bundle.trans (edge u r (by decide) (by omega : p+1 ≤ L) d)
      (Bundle.symm (edge v r (by decide) (by omega : p+1+0 ≤ L) d))

end Stage

end TLCA12.Offset.Pattern.Parameter.Motion
