import TLCA12.PatternPairs
import TLCA12.LiftSiteTrim

/-! A solution at fixed order can be reused at every larger order. -/
namespace TLCA12.Offset.Pattern
open FomegaCollapse Scheme SpanTest
variable {V X : Type} {K W : List Kind} {i : Kind} {xs : List V}
namespace Pairs
variable {ps : Pairs X} {r : Nat} {a b : Form X}

theorem Solvable.raise {q : Nat} (h : ps.Solvable r) (d : r ≤ q) :
    ps.Solvable q := by
  obtain ⟨K,f,s,t,k,g,l,u,c,p⟩ := h
  have up {σ : KSub K K} (b : KSub.Fits r σ) : KSub.Fits q σ :=
    fun ⦃_⦄ x _ => (b x (LiftSite.bound k x)).mono d
  exact ⟨K,f,s,t,fun i a => Nat.le_trans (k i a) d,fun x => (g x).mono d,up l,up u,c,p⟩

end Pairs
end TLCA12.Offset.Pattern
