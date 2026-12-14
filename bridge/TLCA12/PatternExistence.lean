import TLCA12.PatternCost
import TLCA12.PatternMono
import TLCA12.PatternAlignedZero

/-! Consequences which do not require the all-orders obstruction. -/
namespace TLCA12.Offset.Pattern
open FomegaCollapse Scheme SpanTest
variable {V X : Type} {K W : List Kind} {i : Kind} {xs : List V}
namespace Pairs
variable {ps : Pairs X} {r : Nat} {a b : Form X}

theorem higher (h : ps.graph.Safe) (d : 0 < r) : ps.Solvable r :=
  (equivalent.mpr (h.one (List.mem_attach ps.nodes))).raise d

theorem zero (h : ps.graph.Safe) : ps.Solvable 0 ↔ ps.graph.Aligned :=
  ⟨fun a => (equivalent.mp a).aligned,
    fun a => equivalent.mpr (h.zero (List.mem_attach ps.nodes) a)⟩

theorem orderZeroBound (h : ps.graph.Safe) (q : ¬ps.Solvable 0) : 2 ≤ ps.cost :=
  Nat.le_of_not_gt (fun low => q ((zero h).mpr (align low h)))

theorem solutionAtOne (p : ps.graph.Safe) : ps.Solvable 1 :=
  higher p (Nat.le_refl _)

end Pairs
end TLCA12.Offset.Pattern
