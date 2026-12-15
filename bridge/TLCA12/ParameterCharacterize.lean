import TLCA12.ParameterExamine

/-! The finite tests characterize indistinguishability on all proper
expressions of bounded order, without any bound on the images themselves. -/
namespace TLCA12.Offset.Pattern.Parameter.Sight
open TLCA12.Cost FomegaCollapse Spine Scheme SpanTest Mismatch Mismatch.Selector
variable {V W Z K : List Kind} {i j k : Kind}
variable {a b h jn n m p q r u L : Nat}

variable {s t : KSub V W}

theorem Observe.check (e : Observe r s t) {a : Con V k} (o : a.Fits r) :
    Check r k (a.sub s) (a.sub t) := by
  induction k generalizing V W with
  | star => exact e a o
  | arr i j _ ih =>
    rw [Check]
    split
    · exact e.low o (by assumption)
    · have l : i.order ≤ r := Nat.le_of_succ_le (Nat.max_le.mp o.order).1
      rw [← fresh_sub,← fresh_sub]
      exact ih (e.lift l) (a := fresh a) ⟨o.ren _,l⟩

theorem characterize :
    Observe r s t ↔ ∀ ⦃k⦄ (x : KVar V k), k.order ≤ r → Check r k (s x) (t x) := by
  constructor
  · intro e k x l
    exact e.check (a := .var x) l
  · intro u
    exact Same.observe (s := s) (t := t) (fun ⦃_⦄ x l => (u x l).agree)

theorem characterize_all :
    Observe r s t ↔ Same r s t :=
  ⟨fun e _ x l => (characterize.mp e x l).agree,Same.observe⟩

end TLCA12.Offset.Pattern.Parameter.Sight
