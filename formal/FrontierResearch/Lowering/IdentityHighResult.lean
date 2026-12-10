import FrontierResearch.Lowering.PrefixObstruction

/-! A high residual result cannot be an exact F₁ endpoint.

The identity-domain argument handles endpoints which are not convertible to a
universal.  This file handles the complementary shape: after any finite outer
prefix, the residual arrow has a codomain with a genuinely higher-order
universal prefix.  The marker is carried through constructor conversion,
renaming, first-order instantiation, and the unrestricted variable normal form.
It is then incompatible with an exact F₁ result.

This is deliberately a statement about exact endpoints.  A raw Fω lookup can
still have a high result in an arbitrary Ω context; the theorem below says
that such a result cannot also be typed by F₁ at the same type.
-/
namespace FrontierResearch.Lowering.IdentityHighResult

open Problem5 Problem5.Omega OmegaTrace LocalReduction
open ConversionCore ConversionNormal ConversionKeys LocalKinding LocalSubstitution
open PrefixObstruction LookupNormalForm
open FiniteClients (oneSub)

/-! ## Shape of a high residual result -/

/-- A type has an arrow whose codomain is bad, after an arbitrary outer
prefix.  `Bad` is the prefix obstruction from `PrefixObstruction`: it means
that the codomain is convertible to a first-order prefix followed by a
higher-order universal. -/
def ArrowHigh (t : Ty) : Prop :=
  ∃ (ks : List Kind) (a b : Ty),
    Conv t (Wrap ks (.arr a b)) ∧ Bad b

private theorem wrap_all_rename (ks : List Kind) (q : Kind) (b : Ty)
    (r : Nat → Nat) :
    ∃ c, (Wrap ks (.all q b)).rename r = Wrap ks (.all q c) := by
  induction ks generalizing b r with
  | nil => exact ⟨b.rename (upRen r), rfl⟩
  | cons k ks ih =>
      obtain ⟨c, hc⟩ := ih b (r := upRen r)
      exact ⟨c, by simp only [Wrap, Ty.rename, hc]⟩

private theorem bad_rename (h : Bad t) : Bad (t.rename r) := by
  obtain ⟨ks, q, b, hk, hq, cv⟩ := h
  obtain ⟨c, hc⟩ := wrap_all_rename ks q b r
  refine ⟨ks, q, c, hk, hq, ?_⟩
  exact (ConversionNormal.convRename cv r).trans (hc ▸ .refl)

private theorem wrap_all_subst (ks : List Kind) (q : Kind) (b : Ty)
    (s : Nat → Ty) :
    ∃ c, (Wrap ks (.all q b)).subst s = Wrap ks (.all q c) := by
  induction ks generalizing b s with
  | nil => exact ⟨b.subst (liftSub s), rfl⟩
  | cons k ks ih =>
      obtain ⟨c, hc⟩ := ih b (s := liftSub s)
      exact ⟨c, by simp only [Wrap, Ty.subst, hc]⟩

private theorem bad_subst (h : Bad t) : Bad (t.subst s) := by
  obtain ⟨ks, q, b, hk, hq, cv⟩ := h
  obtain ⟨c, hc⟩ := wrap_all_subst ks q b s
  refine ⟨ks, q, c, hk, hq, ?_⟩
  exact (Rigid.raw_sub cv s).trans (hc ▸ .refl)

private theorem wrap_arr_rename_bad (ks : List Kind) (a b : Ty) (r : Nat → Nat)
    (hb : Bad b) :
    ∃ a' b', (Wrap ks (.arr a b)).rename r = Wrap ks (.arr a' b') ∧ Bad b' := by
  induction ks generalizing a b r with
  | nil => exact ⟨a.rename r, b.rename r, rfl, bad_rename hb⟩
  | cons k ks ih =>
      obtain ⟨a', b', shape, bad'⟩ := ih a b (upRen r) hb
      refine ⟨a', b', ?_, bad'⟩
      change Ty.all k ((Wrap ks (.arr a b)).rename (upRen r)) =
        Ty.all k (Wrap ks (.arr a' b'))
      exact congrArg (Ty.all k) shape

private theorem wrap_arr_subst_bad (ks : List Kind) (a b : Ty) (s : Nat → Ty)
    (hb : Bad b) :
    ∃ a' b', (Wrap ks (.arr a b)).subst s = Wrap ks (.arr a' b') ∧ Bad b' := by
  induction ks generalizing a b s with
  | nil => exact ⟨a.subst s, b.subst s, rfl, bad_subst hb⟩
  | cons k ks ih =>
      obtain ⟨a', b', shape, bad'⟩ := ih a b (liftSub s) hb
      refine ⟨a', b', ?_, bad'⟩
      change Ty.all k ((Wrap ks (.arr a b)).subst (liftSub s)) =
        Ty.all k (Wrap ks (.arr a' b'))
      exact congrArg (Ty.all k) shape

private theorem arrowHigh_conv (h : ArrowHigh t) (cv : Conv t u) : ArrowHigh u := by
  obtain ⟨ks, a, b, old, hb⟩ := h
  exact ⟨ks, a, b, (Conv.sym cv).trans old, hb⟩

private theorem arrowHigh_rename (h : ArrowHigh t) : ArrowHigh (t.rename r) := by
  obtain ⟨ks, a, b, cv, hb⟩ := h
  obtain ⟨a', b', shape, hb'⟩ := wrap_arr_rename_bad ks a b r hb
  refine ⟨ks, a', b', ?_, hb'⟩
  exact (ConversionNormal.convRename cv r).trans (shape ▸ .refl)

private theorem arrowHigh_all (q : Kind) (h : ArrowHigh t) :
    ArrowHigh (.all q t) := by
  obtain ⟨ks, a, b, cv, hb⟩ := h
  exact ⟨q :: ks, a, b, by simpa [Wrap] using Conv.all cv, hb⟩

private theorem arrowHigh_inst {q : Kind} {b a : Ty}
    (h : ArrowHigh (.all q b)) :
    ArrowHigh (instantiate b a) := by
  obtain ⟨ks, x, y, cv, hy⟩ := h
  cases ks with
  | nil => exact (NormalInversion.arrow_not_all cv.sym).elim
  | cons k ks =>
      change Conv (.all q b) (.all k (Wrap ks (.arr x y))) at cv
      obtain ⟨same, body⟩ := NormalInversion.all_parts cv
      subst k
      obtain ⟨x', y', shape, hy'⟩ := wrap_arr_subst_bad ks x y (oneSub a) hy
      refine ⟨ks, x', y', ?_, ?_⟩
      · rw [← shape]
        change Conv (instantiate b a) ((Wrap ks (.arr x y)).subst (oneSub a))
        exact Rigid.raw_sub body (oneSub a)
      · exact hy'

/-! ## Normal lookup preserves the marker -/

private theorem elim_arrowHigh {d : List Kind} {A t : Ty}
    (h : Elim d A t) (ha : ArrowHigh A) : ArrowHigh t := by
  induction h with
  | base => exact ha
  | inst h _ ih => exact arrowHigh_inst ih
  | conv h cv _ ih => exact arrowHigh_conv ih cv

theorem normal_arrowHigh {d : List Kind} {A t : Ty}
    (h : NormalUse d A t) (ha : ArrowHigh A) : ArrowHigh t := by
  induction h with
  | elim h => exact elim_arrowHigh h ha
  | @gen q d b t A h cv _ ih =>
      exact arrowHigh_conv (arrowHigh_all q (ih (arrowHigh_rename ha))) cv

/-! ## F₁ cannot have the marked exact result -/

private theorem star_wrap_all {ks : List Kind} {q : Kind} {b t : Ty}
    (h : Star (Wrap ks (.all q b)) t) :
    ∃ c, t = Wrap ks (.all q c) ∧ Star b c := by
  induction ks generalizing t with
  | nil =>
      obtain ⟨c, eq, body⟩ := TraceLowering.star_all h
      exact ⟨c, eq, body⟩
  | cons k ks ih =>
      obtain ⟨u, eq, body⟩ := TraceLowering.star_all h
      obtain ⟨c, shape, tail⟩ := ih body
      exact ⟨c, by simpa [Wrap] using (eq.trans (congrArg (Ty.all k) shape)), tail⟩

private theorem star_wrap_arrow {ks : List Kind} {a b t : Ty}
    (h : Star (Wrap ks (.arr a b)) t) :
    ∃ a' b', t = Wrap ks (.arr a' b') ∧ Star a a' ∧ Star b b' := by
  induction ks generalizing t with
  | nil =>
      obtain ⟨a', b', eq, left, right⟩ := TraceLowering.star_arrow h
      exact ⟨a', b', eq, left, right⟩
  | cons k ks ih =>
      obtain ⟨u, eq, body⟩ := TraceLowering.star_all h
      obtain ⟨a', b', shape, left, right⟩ := ih body
      exact ⟨a', b', by simpa [Wrap] using (eq.trans (congrArg (Ty.all k) shape)), left, right⟩

private theorem f1_wrap_all_kind {d ks : List Kind} {q : Kind} {b : Ty}
    (h : F1.HasKind d (Wrap ks (.all q b)) .star) : F1.FirstKind q := by
  induction ks generalizing d q b with
  | nil =>
      cases h with
      | all hb => infer_instance
  | cons k ks ih =>
      cases h with
      | all hb => exact ih hb

private theorem f1_wrap_arrow_parts {d ks : List Kind} {a b : Ty}
    (h : F1.HasKind d (Wrap ks (.arr a b)) .star) :
    F1.HasKind (ks.reverse ++ d) a .star ∧
      F1.HasKind (ks.reverse ++ d) b .star := by
  induction ks generalizing d a b with
  | nil =>
      cases h with
      | arr ha hb => exact ⟨ha, hb⟩
  | cons k ks ih =>
      cases h with
      | all hb =>
          simpa [List.reverse_cons, List.append_assoc] using
            (ih (d := k :: d) hb)

private theorem f1_not_bad {d : List Kind} {t : Ty}
    (ht : F1.HasKind d t .star) (hbad : Bad t) : False := by
  obtain ⟨ks, q, b, _, hq, cv⟩ := hbad
  let hω := F1.Embedding.hasKind_embed ht
  let n := ConversionKeys.key hω
  have fn : F1.HasKind d n.val .star :=
    (F1.conv_wellKinded (ConversionReflection.key_in_f1 ht)).2
  have toWrap : Conv n.val (Wrap ks (.all q b)) := n.property.2.sym.trans cv
  obtain ⟨w, left, right⟩ := convJoin toWrap
  have same : w = n.val := ConversionNormal.normalStarEq n.property.1 left
  rw [same] at right
  obtain ⟨c, shape, _⟩ := star_wrap_all right
  have fw : F1.HasKind d (Wrap ks (.all q c)) .star := shape ▸ fn
  exact hq (f1_wrap_all_kind fw)

theorem f1_not_arrowHigh {d : List Kind} {t : Ty}
    (ht : F1.HasKind d t .star) (hhigh : ArrowHigh t) : False := by
  obtain ⟨ks, a, b, cv, hbad⟩ := hhigh
  let hω := F1.Embedding.hasKind_embed ht
  let n := ConversionKeys.key hω
  have fn : F1.HasKind d n.val .star :=
    (F1.conv_wellKinded (ConversionReflection.key_in_f1 ht)).2
  have toWrap : Conv n.val (Wrap ks (.arr a b)) := n.property.2.sym.trans cv
  obtain ⟨w, left, right⟩ := convJoin toWrap
  have same : w = n.val := ConversionNormal.normalStarEq n.property.1 left
  rw [same] at right
  obtain ⟨a', b', shape, _, body⟩ := star_wrap_arrow right
  have fw : F1.HasKind d (Wrap ks (.arr a' b')) .star := shape ▸ fn
  have fb := (f1_wrap_arrow_parts fw).2
  have bad' : Bad b' := hbad.conv (starToConv body)
  exact f1_not_bad fb bad'

/-! ## Public endpoint obstruction -/

/-- A normal unrestricted lookup from a marked declaration preserves the high
residual marker, so it cannot be the exact endpoint of an F₁ typing. -/
theorem no_f1_endpoint {d : List Kind} {g : List Ty} {m : Term}
    {A t : Ty} (use : NormalUse d A t) (source : ArrowHigh A)
    (target : F1.HasType d g m t) : False := by
  exact f1_not_arrowHigh (F1.Boundary.typing_is_proper target)
    (normal_arrowHigh use source)

theorem variable_no_f1_endpoint {d : List Kind} {g : List Ty} {i : Nat}
    {A t : Ty} (slot : g[i]? = some A) (source : ArrowHigh A)
    (lookup : Omega.HasType d g (.var i) t)
    (target : F1.HasType d g (.var i) t) : False := by
  exact no_f1_endpoint (LookupNormalForm.of_hasType lookup rfl slot) source target

/-! ## A concrete high-residual control -/

private abbrev U : Ty := Rigid.unitTy
private abbrev highArrow : Ty := .arr U (.all Rigid.high (.arr U U))

private theorem omega_u_kind (d : List Kind) : Omega.HasKind d U .star :=
  .all (.arr (.var rfl) (.var rfl))

private theorem omega_highArrow_kind : Omega.HasKind [] highArrow .star := by
  exact .arr (omega_u_kind []) (.all (.arr (omega_u_kind [Rigid.high])
    (omega_u_kind [Rigid.high])))

private theorem highArrow_source : ArrowHigh highArrow := by
  refine ⟨[], U, .all Rigid.high (.arr U U), .refl, ?_⟩
  refine ⟨[], Rigid.high, .arr U U, trivial, ?_, .refl⟩
  intro hk
  exact F1.not_firstKind_order_two (by simpa [Rigid.high, Rigid.unary] using hk)

/-- The source declaration is Ω-typable, but the same exact high-residual
endpoint cannot be an F₁ typing.  This is the smallest executable control for
the high-inner-kind branch: the obstruction is in the result codomain, not in
the outer arrow. -/
theorem high_residual_control :
    Omega.HasType [] [highArrow] (.var 0) highArrow ∧
      ¬ F1.HasType [] [highArrow] (.var 0) highArrow := by
  refine ⟨.var rfl omega_highArrow_kind, ?_⟩
  intro target
  exact variable_no_f1_endpoint (A := highArrow) (t := highArrow) rfl
    highArrow_source (.var rfl omega_highArrow_kind) target

end FrontierResearch.Lowering.IdentityHighResult
