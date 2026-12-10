import FrontierResearch.Lowering.SimultaneousInputs

/-! Extraction of first-order arrow requests from an exact F₁ endpoint.

The source declaration may contain arbitrary Fω syntax and arbitrary outer
quantifiers.  The endpoint is restricted only by an F₁ kinding derivation.
The first lemma records the elementary consequence that an outer universal
prefix visible in an Fω conversion to that endpoint must itself be
first-order. -/
namespace FrontierResearch.Lowering.ArrowRequests

open Problem5 Problem5.Omega
open ConversionCore ConversionNormal ConversionKeys
open LocalKinding OpenObservations FiniteClients

private theorem star_all_inv {k : Kind} {b c : Ty} (h : Star (.all k b) c) :
    ∃ c', c = .all k c' ∧ Star b c' := by
  induction h with
  | refl => exact ⟨b, rfl, .refl⟩
  | tail h step ih =>
    obtain ⟨c', rfl, prior⟩ := ih
    cases step with
    | all step => exact ⟨_, rfl, .tail prior step⟩

private theorem star_quantify (as : List Kind) (b n : Ty)
    (h : Star (quantify as b) n) :
    ∃ b', n = quantify as b' ∧ Star b b' := by
  induction as generalizing b n with
  | nil => exact ⟨n, rfl, h⟩
  | cons k ks ih =>
    obtain ⟨c, eqn, hc⟩ := ih (.all k b) n h
    obtain ⟨c', eqc, tail⟩ := star_all_inv hc
    refine ⟨c', ?_, tail⟩
    exact eqn.trans (eqc ▸ rfl)

private theorem f1_quantify_inv (as : List Kind) {d : List Kind} {b : Ty}
    (h : F1.HasKind d (quantify as b) .star) :
    F1.FirstContext as ∧ F1.HasKind (as ++ d) b .star := by
  induction as generalizing d b with
  | nil => exact ⟨trivial, h⟩
  | cons k ks ih =>
    obtain ⟨ctx, hb⟩ := ih (d := d) (b := .all k b) h
    cases hb with
    | all body =>
      exact ⟨⟨inferInstance, ctx⟩, body⟩

/-- A first-order endpoint cannot be convertible to a type with a
    higher-order outer universal prefix.  The residual body is returned in
    the corresponding shifted kind context. -/
theorem first_prefix {as : List Kind} {d : List Kind} {b t : Ty}
    (ht : F1.HasKind d t .star)
    (cv : Conv (quantify as b) t) :
    F1.FirstContext as ∧
      ∃ b', F1.HasKind (as ++ d) b' .star ∧ Conv b b' := by
  let nf := ConversionKeys.key (F1.Embedding.hasKind_embed ht)
  have nfF1 : F1.HasKind d nf.val .star :=
    (F1.conv_wellKinded (ConversionReflection.key_in_f1 ht)).2
  obtain ⟨w, left, right⟩ := convJoin (cv.trans nf.property.2)
  have same : w = nf.val := normalStarEq nf.property.1 right
  subst w
  obtain ⟨b', shape, body⟩ := star_quantify as b nf.val left
  obtain ⟨ctx, kb⟩ := f1_quantify_inv as (shape ▸ nfF1)
  refine ⟨ctx, b', ?_, ?_⟩
  · exact kb
  · exact starToConv body

end FrontierResearch.Lowering.ArrowRequests
