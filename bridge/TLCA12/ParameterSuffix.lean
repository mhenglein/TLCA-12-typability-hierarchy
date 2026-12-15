import TLCA12.ParameterRigid

/-! Sharp criterion for replacing a collection of parameters by
pointwise equivalent images inside every proper expression of a fixed order. -/
namespace TLCA12.Offset.Pattern.Parameter.Sight
open TLCA12.Cost FomegaCollapse Spine Scheme SpanTest Mismatch Mismatch.Selector
variable {V W Z K : List Kind} {i j k : Kind}
variable {a b h jn n m p q r u L : Nat}

def Good (r : Nat) (V : List Kind) :=
  ∀ ⦃k⦄ (_ : KVar V k), k.order ≤ r → High r k

def Pointwise (s t : KSub V W) :=
  ∀ ⦃k⦄ (x : KVar V k), Test k (s x) (t x)

theorem Good.same {s t : KSub V W} (u : Good r V) (e : Pointwise s t) :
    Same r s t :=
  fun ⦃_⦄ x l => (u x l).agree (e x)

theorem expansion :
    Observe r (expand V) KSub.identity ↔ Good r V := by
  constructor
  · intro h k x l
    exact necessary (.var x) (characterize_all.mp h x l)
  · intro h
    exact (h.same (fun ⦃_⦄ x => outer_test (.var x))).observe

theorem exact_rule :
    Good r V ↔ ∀ (W : List Kind) (s t : KSub V W), KSub.Fits r s → KSub.Fits r t →
      Pointwise s t → Observe r s t := by
  constructor
  · exact fun h _ _ _ _ _ p => (h.same p).observe
  · intro e
    exact expansion.mp (e V (expand V) KSub.identity expand_ok (fun ⦃_⦄ _ h => h)
      (fun ⦃_⦄ x => outer_test (.var x)))

theorem exact_unbounded :
    Good r V ↔ ∀ (W : List Kind) (s t : KSub V W),
      Pointwise s t → Observe r s t :=
  ⟨fun h _ _ _ p => (h.same p).observe,
    fun e => exact_rule.mpr (fun W s t _ _ => e W s t)⟩

end TLCA12.Offset.Pattern.Parameter.Sight
