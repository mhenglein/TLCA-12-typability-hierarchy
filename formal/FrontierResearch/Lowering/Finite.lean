import FrontierResearch.Lowering.FiniteExamples
import FrontierResearch.Lowering.Shared

/-! Public entry point for the finite specialization theorems. To supply a
table, it suffices to kind-check its constructors in the empty F₁ context. -/
namespace FrontierResearch.Lowering.Finite

open Problem5 Problem5.Omega

theorem of_closed_kinding {slots : List Ty}
    (hg : ∀ i : Fin slots.length, F1.HasKind [] (slots.get i) unaryKind) :
    FiniteSlotFamily slots :=
  ⟨fun _ i => F1.Embedding.hasKind_embed (Shared.closed_kind (hg i)),
   fun _ i => Shared.closed_kind (hg i), fun s i => Shared.closed_sub (hg i) s⟩

end FrontierResearch.Lowering.Finite
