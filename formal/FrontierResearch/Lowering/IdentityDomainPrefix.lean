import FrontierResearch.Lowering.IdentityDomain

/-! A source typing forces the result quantifiers of the identity to be
vacuous whenever its opened domain cannot become a universal. -/
namespace FrontierResearch.Lowering.IdentityDomainPrefix

open Problem5 Problem5.Omega ConversionNormal ConversionCore FiniteClients
open IdentityDomain OpenObservations

/-- Open a prefix at fresh variables even when term assumptions are present.
Each existing assumption is weakened by the length of the prefix. -/
theorem open_under (h : HasType d g m (quantify qs b)) :
    HasType (qs ++ d) (g.map (renameDepth qs.length)) m b := by
  induction qs generalizing b with
  | nil => simpa [quantify, renameDepth] using h
  | cons q qs ih =>
    have outer := ih (b := .all q b) h
    have w := PointwiseSource.under_binder outer q
    have raw := HasType.inst w (HasKind.var (i := 0) (d := q :: qs ++ d) rfl)
    simpa [List.map_map, Function.comp_def, renameDepth,
      PointwiseCarrier.instantiate_fresh] using raw

private theorem shifted_no_universal (ha : NoUniversal a) (n : Nat) :
    NoUniversal (renameDepth n a) := by
  induction n with
  | zero => exact ha
  | succ n ih =>
    intro q u cv
    have raw := Rigid.raw_sub cv (oneSub Rigid.unitTy)
    change Conv (((renameDepth n a).rename Nat.succ).subst (oneSub Rigid.unitTy))
      (.all q (u.subst (liftSub (oneSub Rigid.unitTy)))) at raw
    rw [StateTransition.drop_rename] at raw
    exact ih _ _ raw

/-- The source is any identity judgment at this arrow. After opening the
result prefix, its body is exactly convertible to the weakened domain. -/
theorem vacuity (src : HasType d [] Term.identity (.arr a (quantify qs b)))
    (dom : NoUniversal a) (body : NoUniversal b) : Conv (renameDepth qs.length a) b := by
  have kind := LocalKinding.proper src
  have use := IdentityLookup.body_lookup src (by simp) (LocalTrace.left kind) (LocalTrace.right kind)
  have opened := open_under use
  apply lookup_conv_of_no_universal opened rfl (shifted_no_universal dom _) body

private theorem quantify_conv (qs : List Kind) (cv : Conv a b) :
    Conv (quantify qs a) (quantify qs b) := by
  induction qs generalizing a b with
  | nil => exact cv
  | cons _ _ ih => exact ih (.all cv)

private theorem padded_use (ks qs : List Kind) (first : ∀ q ∈ qs, F1.FirstKind q)
    (src : HasType [] [] Term.identity (quantify ks (.arr a (quantify qs b))))
    (dom : NoUniversal a) (body : NoUniversal b) :
    HasType [] [padded qs] (.var 0) (quantify ks (.arr a (quantify qs b))) := by
  have opened := open_prefix src
  have kind := LocalKinding.proper opened
  have ka := LocalTrace.left kind
  have kb := LocalTrace.right kind
  have pk := F1.Embedding.hasKind_embed (padded_kind first)
  apply close_over pk
  have use := HasType.inst (HasType.var (i := 0) (d := ks) (g := [padded qs]) rfl
    (ProducersSyntax.omega_closed pk)) ka
  change HasType ks [padded qs] (.var 0) (.arr a ((quantify qs (.var qs.length)).subst (oneSub a))) at use
  rw [quantify_subst] at use
  have eq : (Ty.var qs.length).subst (liftSubN qs.length (oneSub a)) = renameDepth qs.length a := by
    simpa [Ty.subst, oneSub] using (liftSubN_at qs.length (oneSub a) 0)
  rw [eq] at use
  exact .conv use (.arr .refl (quantify_conv qs (vacuity opened dom body))) (.arr ka kb)

/-- One declaration, determined by the result prefix alone, serves all
first-order demands in any first-order kind context. The outer source prefix
may bind constructors of arbitrarily high order. -/
theorem all_clients (ks qs : List Kind) (first : ∀ q ∈ qs, F1.FirstKind q)
    (src : HasType [] [] Term.identity (quantify ks (.arr a (quantify qs b))))
    (dom : NoUniversal a) (body : NoUniversal b) :
    F1.HasType [] [] Term.identity (padded qs) ∧
      ∀ {d : List Kind} {t : Ty}, F1.FirstContext d → F1.HasKind d t .star →
      HasType d [quantify ks (.arr a (quantify qs b))] (.var 0) t →
      F1.HasType d [padded qs] (.var 0) t := by
  have hp := padded_kind first
  refine ⟨padded_identity first, ?_⟩
  intro d t ctx kt use
  exact (ExactLookup.variable_iff (i := 0) ctx rfl (Shared.closed_kind hp) kt).mp
    (replace_from_closed (F1.Embedding.hasKind_embed hp) (padded_use ks qs first src dom body) use)

end FrontierResearch.Lowering.IdentityDomainPrefix
