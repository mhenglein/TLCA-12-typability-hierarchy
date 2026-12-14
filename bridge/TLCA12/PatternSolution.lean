import TLCA12.PatternGraph
import TLCA12.SpanTestSpell

/-! One assignment and two commuting substitutions realize the entire graph. -/
namespace TLCA12.Offset.Pattern
open FomegaCollapse Scheme SpanTest
variable {V : Type} {K W : List Kind} {i : Kind} {xs : List V}
namespace Graph

def Solution (G : Graph V) (r : Nat) :=
  ∃ (K : List Kind) (A : V → Ty K) (s t : KSub K K),
    Bounded r K ∧ (∀ x, (A x).Fits r) ∧ KSub.Fits r s ∧ KSub.Fits r t ∧
    Commute s t ∧
    (∀ ⦃x a b⦄, G.fork x a b → (A x).Conv (.arr (A a) (A b))) ∧
    (∀ ⦃x y⦄, G.ask x y → ((A x).sub s).Conv ((A y).sub t))

end Graph
end TLCA12.Offset.Pattern
