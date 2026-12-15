import TLCA12.ParameterSharp

/-! Compare constructor images at an order bound r. A proper type can
test any value below r at a neutral head, including a function value. -/
namespace TLCA12.Offset.Pattern.Parameter.Sight
open TLCA12.Cost FomegaCollapse Spine Scheme SpanTest Mismatch Mismatch.Selector
variable {V W Z K : List Kind} {i j k : Kind}
variable {a b h jn n m p q r u L : Nat}

def Agree (r : Nat) : (k : Kind) → {V : List Kind} → Con V k → Con V k → Prop
  | .star, _, a, b => a.Conv b
  | .arr i j, V, a, b => ((Kind.arr i j).order < r → a.Conv b) ∧
    ∀ {W} (s : KSub V W) (x : Con W i), Agree r j ((a.sub s).ap x) ((b.sub s).ap x)

namespace Agree
variable {x y z : Con V k}

theorem low (e : Agree r k x y) (l : k.order < r) : x.Conv y := by
  cases k with
  | star => exact e
  | arr => exact e.1 l

theorem exactness (e : x.Conv y) : Agree r k x y := by
  induction k generalizing V with
  | star => exact e
  | arr i j _ ih => exact ⟨fun _ => e,fun s a => ih (.ap (e.sub s) (.refl a))⟩

theorem trans (e : Agree r k x y) (f : Agree r k y z) : Agree r k x z := by
  induction k generalizing V with
  | star => exact Con.Conv.trans e f
  | arr i j _ ih =>
    exact ⟨fun l => (e.1 l).trans (f.1 l),fun s a => ih (e.2 s a) (f.2 s a)⟩

theorem sub (e : Agree r k x y) (s : KSub V W) : Agree r k (x.sub s) (y.sub s) := by
  cases k with
  | star => exact Con.Conv.sub e s
  | arr i j =>
    refine ⟨fun l => (e.1 l).sub s,?_⟩
    intro Z u a
    rw [Con.sub_sub,Con.sub_sub]
    exact e.2 _ a

theorem test (e : Agree r k x y) : Test k x y := by
  induction k generalizing V with
  | star => exact e
  | arr i j _ ih => exact fun {_} s a => ih (e.2 s a)

theorem ap {f g : Con V (.arr i j)} (e : Agree r _ f g) (a : Con V i) :
    Agree r j (f.ap a) (g.ap a) := by
  simpa only [Con.sub_id] using e.2 KSub.identity a

theorem lam {a b : Con (i :: V) j} (e : Agree r j a b) :
    Agree r (.arr i j) (.lam a) (.lam b) := by
  refine ⟨fun h => .lam (e.low (Nat.lt_of_le_of_lt (Nat.le_max_right _ _) h)),?_⟩
  intro W s x
  exact trans (exactness (.beta _ _))
    (trans ((e.sub (s.lift i)).sub (KSub.first x)) (exactness (.symm (.beta _ _))))

end Agree

end TLCA12.Offset.Pattern.Parameter.Sight
