import FrontierResearch.Lowering.ProbeLiveTemplate
import FrontierResearch.Lowering.ProbeLiveTwice

namespace LiveInputsReview
open FrontierResearch FrontierResearch.Problem5 FrontierResearch.Problem5.Omega
open FrontierResearch.Lowering ProbeLiveFamily ProbeLiveSupport ProbeLiveTwice
open ArrowPrefixes
open Rigid (high unary)

private theorem ku : F1.HasKind d U .star := .all (.arr (.var rfl) (.var rfl))

-- The second occurrence of X is erased by a constructor redex.
-- Its binder takes a constructor of order two, outside F₁.
private def hidden := Ty.all .star (.arr (.var 0)
  (.app (.abs high U) (.abs unary (.app (.var 0) (.var 1)))))

private theorem kh : HasKind d hidden .star :=
  .all (.arr (.var rfl) (.app (.abs (F1.Embedding.hasKind_embed ku))
    (.abs (.app (.var rfl) (.var rfl)))))

private theorem read : HasType d [hidden] (.var 0) (returns U) :=
  .conv (.var rfl kh) (.all (.arr .refl .beta))
    (.all (.arr (.var rfl) (F1.Embedding.hasKind_embed ku)))

-- Select one replacement before using it in a larger kind context.
theorem erased :
    ∃ q, F1.HasKind [] q .star ∧ Has [.star] q ∧
      F1.HasType [.star,high] [q] (.var 0) (.arr (.var 0) U) := by
  obtain ⟨q,kq,hq,all⟩ := lower (k := .star) inferInstance (kh (d := [])) ⟨_,_,.refl⟩
    (.all (.arr (.var rfl) ku)) (unequal ku) read
  exact ⟨q,kq,hq,all (.arr (.var rfl) ku)
    (.inst (read (d := [.star,high])) (.var (i := 0) rfl))⟩

private def flip := Ty.all .star (.arr U (.var 0))
private theorem kf : F1.HasKind d flip .star := .all (.arr ku (.var rfl))
theorem reverse :
    ∃ q, F1.HasKind [] q .star ∧ Has [.star] q ∧
      F1.HasType [] [q] (.var 0) flip := by
  have asym : Unequal .input flip :=
    ⟨[.star],U,.var 0,fun _ => True,.refl,closed ku,live 0⟩
  have rd : HasType [] [flip] (.var 0) flip := .var rfl (F1.Embedding.hasKind_embed kf)
  obtain ⟨q,kq,hq,all⟩ := lower (k := .star) inferInstance (F1.Embedding.hasKind_embed kf)
    ⟨_,_,.refl⟩ kf asym rd
  exact ⟨q,kq,hq,all kf rd⟩

-- The same output template at distinct positions under different prefixes.
open ProbeLiveTemplate
private def a : Request :=
  ⟨[.star],0,.var 0,⟨inferInstance,trivial⟩,rfl,.var rfl⟩
private def b : Request :=
  ⟨[unary,.star],1,.var 1,⟨inferInstance,inferInstance,trivial⟩,rfl,.var rfl⟩

theorem across :
    ∃ p, HasKind [] p .star ∧ Has [unary] p ∧
      ∀ r : Request, r = a ∨ r = b → HasType [] [p] (.var 0) r.type := by
  apply (ProbeLiveTemplate.exact_iff _ inferInstance).mpr
  refine ⟨.var 0,.var rfl,?_⟩
  rintro r (rfl | rfl) <;> exact .refl

#print axioms erased
#print axioms reverse
#print axioms across
#print axioms ProbeLiveFamily.exact_iff
#print axioms ProbeLiveTemplate.exact_iff
end LiveInputsReview
