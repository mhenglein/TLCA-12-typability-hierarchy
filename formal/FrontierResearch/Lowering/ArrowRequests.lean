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

/-- Recover the first-order kinds and the open body of a well-kinded prefix. -/
theorem f1_quantify_inv (as : List Kind) {d : List Kind} {b : Ty}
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

private theorem closed_renameDepth {a : Ty} (ka : HasKind [] a .star) :
    ∀ n, renameDepth n a = a := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [renameDepth, ih]
    rw [← ConversionNormal.substVarRename]
    exact Shared.closed_omega_sub ka _

private theorem open_lookup {a b : Ty} {ds : List Kind}
    (ka : HasKind [] a .star)
    (h : HasType [] [a] (.var 0) (quantify ds b)) :
    HasType ds [a] (.var 0) b := by
  have opened := IdentityDomainPrefix.open_under h
  simpa only [List.map_cons, List.map_nil, List.append_nil,
    closed_renameDepth ka _] using opened

private theorem star_arr_inv {a b c : Ty} (h : Star (.arr a b) c) :
    ∃ c₁ c₂, c = .arr c₁ c₂ ∧ Star a c₁ ∧ Star b c₂ := by
  induction h with
  | refl => exact ⟨a, b, rfl, .refl, .refl⟩
  | tail h step ih =>
    obtain ⟨c₁, c₂, rfl, left, right⟩ := ih
    cases step with
    | arr leftStep rightStep =>
      exact ⟨_, _, rfl, .tail left leftStep, .tail right rightStep⟩

theorem eliminate_arrow {d ks : List Kind} {a t x y : Ty}
    (decl : Conv (quantify ks (.arr x y)) a)
    (look : LookupNormalForm.Elim d a t) :
    ∃ keep done xs,
      ks = keep ++ done ∧
      DomainHeads.Arguments d done xs ∧
      Conv ((quantify keep (.arr x y)).subst (prefixSub xs)) t := by
  induction look with
  | base =>
      exact ⟨ks, [], [], (List.append_nil _).symm, .nil, by
        change Conv ((quantify ks (.arr x y)).subst Ty.var) a
        rw [tyIdentity]
        exact decl⟩
  | conv h cv _ ih =>
      obtain ⟨keep, done, xs, same, args, prior⟩ := ih
      exact ⟨keep, done, xs, same, args, prior.trans cv⟩
  | @inst q body z _ kz ih =>
      obtain ⟨keep, tail, xs, same, args, prior⟩ := ih
      rcases keep.eq_nil_or_concat with rfl | ⟨rest, k, last⟩
      · have done_eq : ks = tail := by simpa using same
        subst tail
        change Conv (.arr _ _) (.all q body) at prior
        exact (NormalInversion.arrow_not_all prior).elim
      · rw [last, List.concat_eq_append, IdentityDomainClass.quantify_append] at prior
        obtain ⟨rfl, parts⟩ := NormalInversion.all_parts prior
        refine ⟨rest, k :: tail, z :: xs, ?_, .cons kz args, ?_⟩
        · simpa [last, List.concat_eq_append, List.append_assoc] using same
        · rw [← instantiate_prefix]
          exact Rigid.raw_sub parts (oneSub z)

/-- Extract all source-prefix arguments from a closed lookup whose exact
    endpoint is first-order.  The endpoint may have its own first-order
    universal prefix. -/
theorem extract {a : Ty} {outer : List Kind} {domain result t : Ty}
    (source_kind : HasKind [] a .star)
    (shape : Conv a (quantify outer (.arr domain result)))
    (use : HasType [] [a] (.var 0) t)
    (target : F1.HasKind [] t .star) :
    ∃ ds xs D R,
      F1.FirstContext ds ∧
      DomainHeads.Arguments ds outer xs ∧
      F1.HasKind ds D .star ∧
      F1.HasKind ds R .star ∧
      Conv (domain.subst (prefixSub xs)) D ∧
      Conv (result.subst (prefixSub xs)) R ∧
      Conv (quantify ds (.arr D R)) t := by
  let nf := ConversionKeys.key (F1.Embedding.hasKind_embed target)
  have nfF1 : F1.HasKind [] nf.val .star :=
    (F1.conv_wellKinded (ConversionReflection.key_in_f1 target)).2
  obtain ⟨ds, c, nf_shape, c_kind, c_normal, noAll⟩ :=
    IdentityDomainClass.strip (LocalKinding.key_kind
      (F1.Embedding.hasKind_embed target)) nf.property.1
  obtain ⟨ctx, cF1raw⟩ := f1_quantify_inv ds (nf_shape ▸ nfF1)
  have cF1 : F1.HasKind ds c .star := by simpa using cF1raw
  have use_nf : HasType [] [a] (.var 0) nf.val :=
    .conv use nf.property.2 (LocalKinding.key_kind (F1.Embedding.hasKind_embed target))
  have use_quant : HasType [] [a] (.var 0) (quantify ds c) :=
    nf_shape ▸ use_nf
  have opened : HasType ds [a] (.var 0) c :=
    open_lookup source_kind use_quant
  cases LookupNormalForm.of_hasType opened rfl (by rfl) with
  | gen _ cv _ =>
      exact (noAll _ _ (Conv.sym cv)).elim
  | elim e =>
      obtain ⟨keep, done, xs, split, args, cv⟩ :=
        eliminate_arrow (d := ds) (ks := outer) (a := a) (t := c)
          shape.sym e
      rcases keep.eq_nil_or_concat with rfl | ⟨rest, k, last⟩
      · have all_done : outer = done := by simpa using split
        subst done
        have cvArr : Conv (.arr (domain.subst (prefixSub xs))
            (result.subst (prefixSub xs))) c := by
          simpa [quantify, Ty.subst] using cv
        let cn := ConversionKeys.key (F1.Embedding.hasKind_embed cF1)
        have cnF1 : F1.HasKind ds cn.val .star :=
          (F1.conv_wellKinded (ConversionReflection.key_in_f1 cF1)).2
        obtain ⟨w, left, right⟩ := convJoin (cvArr.trans cn.property.2)
        have same : w = cn.val := normalStarEq cn.property.1 right
        subst w
        obtain ⟨D, R, arr_shape, leftStar, rightStar⟩ := star_arr_inv left
        have arrF1 : F1.HasKind ds (.arr D R) .star := arr_shape ▸ cnF1
        cases arrF1 with
        | arr hD hR =>
            have cn_to_arr : Conv cn.val (.arr D R) := arr_shape ▸ .refl
            have c_to_arr : Conv c (.arr D R) := cn.property.2.trans cn_to_arr
            have nf_to_c : Conv nf.val (quantify ds c) := nf_shape ▸ .refl
            have nf_to_arr : Conv nf.val (quantify ds (.arr D R)) :=
              nf_to_c.trans (quantify_conv ds c_to_arr)
            exact ⟨ds, xs, D, R, ctx, args, hD, hR,
              starToConv leftStar, starToConv rightStar,
              (Conv.sym (nf.property.2.trans nf_to_arr))⟩
      · rw [last, List.concat_eq_append, IdentityDomainClass.quantify_append] at cv
        exact (noAll _ _ (Conv.sym cv)).elim

end FrontierResearch.Lowering.ArrowRequests
