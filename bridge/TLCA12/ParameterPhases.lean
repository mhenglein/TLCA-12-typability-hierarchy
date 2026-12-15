import TLCA12.ParameterReadPrice

/-! Each phase carries a left-hand array and a pair of independent
rows. Inside the exposed interval we use the array. At the end of
the interval we use the opposite reading of the first array. -/
namespace TLCA12.Offset.Pattern.Parameter.Motion
open TLCA12.Cost FomegaCollapse Spine Scheme SpanTest Mismatch Mismatch.Selector Compact
variable {V W Z K : List Kind} {i j k : Kind}
variable {a b h jn n m p q r u L : Nat}

abbrev Panel (a j : Nat) := Bundle.pair (Live a j) (.pair (Row a) (Row a))

structure Stage (V : List Kind) (a j : Nat) where
  front : Nat → (Live a j).Val V
  side : Nat → Bool → (Row a).Val V

namespace Stage
variable {j : Nat} (X : Stage V a j)

def sheet (p : Nat) : (Panel a j).Val V :=
  (X.front p,X.side p false,X.side p true)

def atEnd (L p : Nat) (d : Bool) : (Row a).Val V :=
  if p = L then view a j true d (X.front 0)
  else if p ≤ a+1 then view a j false d (X.front p)
  else X.side p d

structure Flow (L : Nat) (s t : KSub V V) : Prop where
  letters : ∀ p ≤ a, (Live a j).near ((Live a j).sub (X.front p) s)
    ((Live a j).sub (X.front (p+1)) t)
  faces : ∀ p < L, ∀ d, (Row a).near ((Row a).sub (X.atEnd L p d) s)
    ((Row a).sub (X.atEnd L (p+1) d) t)

def Small (h c L : Nat) := ∀ p < L, (Panel a j).fits h c (X.sheet p)

variable {X : Stage V a j} {c : Nat}

theorem front_ok (e : X.Small h c L) (l : p < L) :
    (Live a j).fits h c (X.front p) := (e p l).1

theorem end_ok (e : X.Small h c L) (b : j ≤ h) (pos : 0 < L) (l : p ≤ L) (d : Bool) :
    (Row a).fits h (reading h c) (X.atEnd L p d) := by
  rw [atEnd]
  split
  · exact view_price _ _ b (front_ok e pos)
  split
  · exact view_price _ _ b (front_ok e (by omega))
  · obtain ⟨u,v⟩ := (e p (by omega)).2
    cases d
    · exact Bundle.raise u (reading_ge h c)
    · exact Bundle.raise v (reading_ge h c)

theorem panel_nodes (a j : Nat) : (Panel a j).nodes = 3*a+j+4 := by
  unfold Panel Live Row
  rw [Bundle.nodes,Bundle.nodes,strip_nodes,strip_nodes,rest_nodes]
  change a+1 + (j+1) + (a+1+(a+1)) = _
  omega

end Stage

end TLCA12.Offset.Pattern.Parameter.Motion
