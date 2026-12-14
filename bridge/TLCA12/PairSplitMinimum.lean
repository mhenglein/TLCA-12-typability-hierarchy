import TLCA12.PairSplitFinite

/-! The prior lower bound also applies with any set of marked vertices. -/
namespace TLCA12.Offset.PairSplit
open FomegaCollapse Scheme PairShape Network

variable {K : List Kind} {r : Nat} {s t : KSub K K}
  {X V E : Type} {G : Diagram V E X} {p : V → Option Tm}
  {A : V → Con K .star} {B : E → Con K .star}
  {P Q : Con K .star} {S : V → Prop} {v : V} {e : E} {i j n : Nat}

theorem minimum (tiny : ∀ v a, p v = some a → a.nodes < 2) (sol : Marked G p r S) :
    AtOrder 0 G.d p := by
  obtain ⟨K,s,t,A,B,g,c,_⟩ := sol
  exact smaller_network (G := Adapter.withWords G [false] [true]) tiny
    ((commuting_test (G := G)).mp ⟨K,s,t,A,B,g,c⟩)

end TLCA12.Offset.PairSplit
