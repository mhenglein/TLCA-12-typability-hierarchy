import TLCA12.Source
import TLCA12.Target
import FomegaCollapse

/-! TLCA #12 for the original repository predicates. The mathematical collapse
step is FomegaCollapse.collapse from the independent development pinned by Lake.
The two translations here make the comparison a theorem of Lean. -/
namespace TLCA12
open FrontierResearch.Problem5 FrontierResearch.Problem5.Omega

/-- Open terms keep their free indices and number of declarations. The types
of the assumptions and the result may change. Only one free ground name is used. -/
theorem lower {d : List Kind} {g : List Ty} {m : Term} {a : Ty}
    (hg : ∀ t ∈ g, HasKind d t .star) (ht : HasType d g m a) :
    ∃ (g' : List Ty) (b : Ty), g'.length = g.length ∧
      (∀ t ∈ g', F1.HasKind [.star] t .star) ∧ F1.HasType [.star] g' m b := by
  obtain ⟨Γ, e⟩ := representCtx hg
  obtain ⟨_, _, src⟩ := encodeTyping ht Γ e
  obtain ⟨Δ, _, len, out⟩ := FomegaCollapse.collapse src
  have tgt := lowerRanked (out.toRanked FomegaCollapse.Target.singletonNames)
  rw [read_encode] at tgt
  refine ⟨_, _, ?_, ?_, tgt⟩
  · rw [List.length_map, List.length_map, len, ← e, List.length_map]
  · intro t h
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp h
    obtain ⟨u, _, rfl⟩ := List.mem_map.mp hc
    exact readFits (FomegaCollapse.Target.read_fits FomegaCollapse.Target.singletonNames u)

/-- The forward implication in TLCA problem 12, with no restriction on m. -/
theorem collapse (m : Term) : Omega.Typable m → F1.Typable m := by
  rintro ⟨_, _, _, hg, ht⟩
  obtain ⟨g, b, _, hg', ht'⟩ := lower hg ht
  exact ⟨[.star], g, b, ⟨F1.firstKind_star, trivial⟩, hg', ht'⟩

theorem typable_iff (m : Term) : Omega.Typable m ↔ F1.Typable m :=
  ⟨collapse m, F1.Embedding.typable_embed⟩

end TLCA12
