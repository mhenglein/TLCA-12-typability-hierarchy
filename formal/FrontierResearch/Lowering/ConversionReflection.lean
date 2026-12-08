import FrontierResearch.Lowering.ConversionKeys
import FrontierResearch.Problem5.F1.Boundary
import FrontierResearch.Problem5.F1.Embedding

/-! Between first-order endpoints, every raw Fω constructor conversion can be
replayed using kind-checked F₁ steps. This includes changing a finite argument
inside the body of a higher-order instantiation. -/
namespace FrontierResearch.Lowering.ConversionReflection

open Problem5 Problem5.Omega ConversionCore

private theorem par_f1 {t u : Ty} (step : Par t u) (hk : F1.HasKind d t k) :
    F1.Conv d k t u := by
  induction step generalizing d k with
  | var => exact .refl hk
  | arr _ _ ia ib => cases hk with | arr ha hb => exact .arr (ia ha) (ib hb)
  | all _ ih => cases hk with | all hb => exact .all (ih hb)
  | abs _ ih => cases hk with | abs hb => exact .abs (ih hb)
  | app _ _ ihf iha => cases hk with | app hf ha => exact .app (ihf hf) (iha ha)
  | beta _ _ ihb iha =>
    cases hk with
    | app hf ha =>
      cases hf with
      | abs hb =>
        have cb := ihb hb
        have ca := iha ha
        have hb' := (F1.conv_wellKinded cb).2
        have ha' := (F1.conv_wellKinded ca).2
        exact .trans (.app (.abs cb) ca) (.beta hb' ha' (F1.Boundary.kind_instantiate hb' ha'))

private theorem star_f1 {t u : Ty} (steps : Star t u) (hk : F1.HasKind d t k) :
    F1.Conv d k t u := by
  induction steps with
  | refl => exact .refl hk
  | tail _ step ih =>
    exact .trans ih (par_f1 step (F1.conv_wellKinded ih).2)

/-- Intermediate steps of the supplied unrestricted conversion may use arbitrary
kinds. A common reduct can be reached from each restricted endpoint inside F₁. -/
theorem reflect_conv (ha : F1.HasKind d a k) (hb : F1.HasKind d b k)
    (h : Conv a b) : F1.Conv d k a b := by
  obtain ⟨u, h1, h2⟩ := convJoin h
  exact .trans (star_f1 h1 ha) (.sym (star_f1 h2 hb))

theorem conv_iff (ha : F1.HasKind d a k) (hb : F1.HasKind d b k) :
    Conv a b ↔ F1.Conv d k a b :=
  ⟨reflect_conv ha hb, F1.Embedding.conv_embed⟩

private theorem lift_congr {s r : Nat → Ty} (h : ∀ i, Conv (s i) (r i)) :
    ∀ i, Conv (liftSub s i) (liftSub r i)
  | 0 => .refl
  | i+1 => ConversionNormal.convRename (h i) Nat.succ

private theorem subst_congr (b : Ty) {s r : Nat → Ty} (h : ∀ i, Conv (s i) (r i)) :
    Conv (b.subst s) (b.subst r) := by
  induction b generalizing s r with
  | var i => exact h i
  | arr _ _ ia ib => exact .arr (ia h) (ib h)
  | all _ _ ib => exact .all (ib (lift_congr h))
  | abs _ _ ib => exact .abs (ib (lift_congr h))
  | app _ _ ihf iha => exact .app (ihf h) (iha h)

/-- A first-order body can inspect its input at any number of positions and under
binders. Replacing the argument by any well-kinded convertible representative
preserves restricted conversion at the result. -/
theorem instantiate_congr (body : F1.HasKind (q :: d) b k)
    (ha : F1.HasKind d a q) (ha' : F1.HasKind d a' q) (eq : Conv a a') :
    F1.Conv d k (instantiate b a) (instantiate b a') := by
  apply reflect_conv (F1.Boundary.kind_instantiate body ha) (F1.Boundary.kind_instantiate body ha')
  apply subst_congr
  intro i
  cases i with
  | zero => exact eq
  | succ => exact .refl

/-- The executable normalizer started at an F₁ argument returns a representative
reachable by kind-checked F₁ conversion. -/
theorem key_in_f1 (h : F1.HasKind d a k) :
    F1.Conv d k a (ConversionKeys.key (F1.Embedding.hasKind_embed h)).val := by
  let out := ConversionKeys.key (F1.Embedding.hasKind_embed h)
  obtain ⟨w, haw, how⟩ := convJoin out.property.2
  have eq := ConversionNormal.normalStarEq out.property.1 how
  exact eq ▸ star_f1 haw h

/-- Each component of a high instance with an F₁ body may be computed once
at the canonical argument, even if that argument is used below binders. -/
theorem instantiate_key (body : F1.HasKind (q :: d) b k) (arg : F1.HasKind d a q) :
    F1.Conv d k (instantiate b a)
      (instantiate b (ConversionKeys.key (F1.Embedding.hasKind_embed arg)).val) := by
  have h := key_in_f1 arg
  exact instantiate_congr body arg (F1.conv_wellKinded h).2 (F1.Embedding.conv_embed h)

end FrontierResearch.Lowering.ConversionReflection
