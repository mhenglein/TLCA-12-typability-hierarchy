import TLCA12.ParameterCharacterize

/-! Expand only the curried result spine. The expansion preserves
all complete tests. We do not identify a functional parameter with its expansion. -/
namespace TLCA12.Offset.Pattern.Parameter.Sight
open TLCA12.Cost FomegaCollapse Spine Scheme SpanTest Mismatch Mismatch.Selector
variable {V W Z K : List Kind} {i j k : Kind}
variable {a b h jn n m p q r u L : Nat}

def outer : (k : Kind) → {V : List Kind} → Con V k → Con V k
  | .star, _, a => a
  | .arr _ j, _, a => .lam (outer j (fresh a))

theorem outer_sub (a : Con V k) (s : KSub V W) :
    (outer k a).sub s = outer k (a.sub s) := by
  induction k generalizing V W with
  | star => rfl
  | arr i j _ ih => rw [outer,outer,Con.sub,ih,fresh_sub]

theorem outer_ok {a : Con V k} (o : a.Fits r) : (outer k a).Fits r := by
  induction k generalizing V with
  | star => exact o
  | arr i j _ ih =>
    exact ⟨o.order,ih (a := fresh a) ⟨o.ren _,Nat.le_of_succ_le (Nat.max_le.mp o.order).1⟩⟩

theorem outer_ap (a : Con V (.arr i j)) (x : Con V i) :
    ((outer _ a).ap x).Conv (outer _ (a.ap x)) := by
  apply Con.Conv.trans (.beta _ _)
  unfold Con.openAt
  rw [outer_sub,fresh_open]
  exact .refl _

theorem outer_test (a : Con V k) : Test k (outer k a) a := by
  induction k generalizing V with
  | star => exact Con.Conv.refl _
  | arr i j _ ih =>
    intro W s x
    rw [outer_sub]
    exact chain (fromConv (outer_ap _ x)) (ih _)

def expand (V : List Kind) : KSub V V := fun ⦃k⦄ x => outer k (.var x)

theorem expand_ok : KSub.Fits r (expand V) := fun ⦃_⦄ _ h => outer_ok h

end TLCA12.Offset.Pattern.Parameter.Sight
