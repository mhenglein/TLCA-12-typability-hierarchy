import TLCA12.PatternExistence
import TLCA12.PatternNecessarySafe

/-! All finite systems of shared arrow patterns, classified at every
constructor order. The graph makes no reference to a typing. -/
namespace TLCA12.Offset.Pattern
open FomegaCollapse Scheme SpanTest
variable {V X : Type} {K W : List Kind} {i : Kind} {xs : List V}
namespace Graph
variable {G : Graph V} {r : Nat}

theorem Solution.raise {q : Nat} (h : G.Solution r) (d : r ≤ q) :
    G.Solution q := by
  obtain ⟨K,f,s,t,k,g,l,u,c,p,a⟩ := h
  have up {σ : KSub K K} (b : KSub.Fits r σ) : KSub.Fits q σ :=
    fun ⦃_⦄ x _ => (b x (LiftSite.bound k x)).mono d
  exact ⟨K,f,s,t,fun i a => Nat.le_trans (k i a) d,fun x => (g x).mono d,up l,up u,c,p,a⟩

theorem criterion (fin : ∀ v, v ∈ xs) :
    G.Solution r ↔ G.Safe ∧ (0 < r ∨ G.Aligned) := by
  constructor
  · intro h
    refine ⟨h.safe,?_⟩
    cases r with
    | zero => exact Or.inr h.aligned
    | succ => exact Or.inl (Nat.succ_pos _)
  · rintro ⟨h,e|e⟩
    · exact (h.one fin).raise e
    · exact (h.zero fin e).raise (Nat.zero_le _)

end Graph

namespace Pairs
variable {ps : Pairs X} {r : Nat} {a b : Form X}

theorem criterion : ps.Solvable r ↔ ps.graph.Safe ∧ (0 < r ∨ ps.graph.Aligned) :=
  equivalent.trans (Graph.criterion (List.mem_attach ps.nodes))

theorem collapse : (∃ n, ps.Solvable n) ↔ ps.Solvable 1 :=
  ⟨fun ⟨_,p⟩ => solutionAtOne (criterion.mp p).1,fun p => ⟨_,p⟩⟩

theorem strict :
    (ps.Solvable 1 ∧ ¬ps.Solvable 0) ↔ ps.graph.Safe ∧ ¬ps.graph.Aligned := by
  constructor
  · rintro ⟨h,n⟩
    have s := (criterion.mp h).1
    exact ⟨s,fun a => n ((zero s).mpr a)⟩
  · rintro ⟨s,n⟩
    exact ⟨solutionAtOne s,fun h => n ((zero s).mp h)⟩

theorem size (h : ps.Solvable r) (e : ¬ps.Solvable 0) : 2 ≤ ps.cost :=
  orderZeroBound (criterion.mp h).1 e

theorem variable_iff : Test a b r ↔
    (graph [(a,b)]).Safe ∧ (0 < r ∨ (graph [(a,b)]).Aligned) :=
  test.trans criterion

end Pairs
end TLCA12.Offset.Pattern
