import FrontierResearch.Lowering.ConstantQueries

/-!
# Eta expansion for a proper input

The source-side inverse uses the ordinary unary constructor `S` through the
proper eta expansion `λX.S X`.  This file proves the exact in-place fact needed
by the composition argument: after replacing a well-kinded `S : ★ → ★` by
`λX.S X`, every well-kinded F₁ proper type is β-convertible to its original
form.  The proof first normalizes, then follows the normal syntax.  A bare `S`
at unary kind is intentionally excluded; the final theorem records that
boundary.
-/

namespace FrontierResearch.Lowering.ProperEta

open Problem5 Problem5.Omega ConversionNormal
open F1
open ConstantQueries
open FiniteClients

abbrev unary : Kind := Rigid.unary

/-- The eta-expanded ordinary unary constructor used by the inverse map. -/
def etaExpansion : Ty := .abs .star (.app (.var 1) (.var 0))

/-- In-place replacement of the distinguished ordinary unary variable. -/
def etaSub : Nat → Ty := ConstantQueries.replace etaExpansion

private def liftedEtaSub (depth : Nat) : Nat → Ty := liftSubN depth etaSub

private theorem other (depth i : Nat) (ne : i ≠ depth) :
    liftedEtaSub depth i = .var i := by
  induction depth generalizing i with
  | zero =>
      cases i with
      | zero => exact False.elim (ne rfl)
      | succ => rfl
  | succ depth ih =>
      cases i with
      | zero => rfl
      | succ j =>
          change (liftedEtaSub depth j).rename Nat.succ = .var (j + 1)
          rw [ih _ (fun h => ne (congrArg Nat.succ h))]
          rfl

private theorem at_depth (depth : Nat) :
    liftedEtaSub depth depth =
      .abs .star (.app (.var (depth + 1)) (.var 0)) := by
  induction depth with
  | zero => rfl
  | succ depth ih =>
      change (liftedEtaSub depth depth).rename Nat.succ = _
      rw [ih]
      rfl

private theorem not_abs (h : F1.HasKind d t .star) :
    ∀ j b, t ≠ .abs j b := by
  rintro j b rfl
  cases h

private theorem not_distinguished_var
    (h : F1.HasKind (pre ++ (unary :: tail)) t .star) :
    t ≠ .var pre.length := by
  rintro rfl
  cases h with
  | var look =>
      simp [unary, Rigid.unary] at look

private theorem normal_proper
    (t : Ty) {pre tail : List Kind} {k : Kind}
    (hk : F1.HasKind (pre ++ (unary :: tail)) t k)
    (hn : BetaNormal t)
    (nf : ∀ j b, t ≠ .abs j b)
    (ne : t ≠ .var pre.length) :
    Omega.Conv (t.subst (liftedEtaSub pre.length)) t := by
  induction t generalizing pre k with
  | var i =>
      rw [Ty.subst, other _ i (fun h => ne (congrArg Ty.var h))]
      exact .refl
  | arr a b iha ihb =>
      cases hk with
      | arr ka kb =>
          cases hn with
          | arr na nb =>
              exact .arr
                (iha ka na (not_abs ka) (not_distinguished_var ka))
                (ihb kb nb (not_abs kb) (not_distinguished_var kb))
  | all q b ih =>
      cases hk with
      | all kb =>
          cases hn with
          | all nb =>
              exact Omega.Conv.all (ih (pre := q :: pre) kb nb
                (not_abs kb) (not_distinguished_var (pre := q :: pre) kb))
  | abs j b ih => exact (nf j b rfl).elim
  | app f x ihf ihx =>
      cases hk with
      | app kf kx =>
          cases hn with
          | app fnorm xnorm f_not_abs =>
              have arg := ihx kx xnorm (not_abs kx) (not_distinguished_var kx)
              by_cases eq : f = .var pre.length
              · subst f
                simp only [Ty.subst, at_depth]
                exact Omega.Conv.trans Omega.Conv.beta (.app .refl arg)
              · exact .app
                  (ihf kf fnorm f_not_abs eq) arg

/-- Main in-place theorem.  It covers arbitrary first-order ambient variables,
ordinary quantifiers, and constructor beta redexes in a proper F₁ type. -/
theorem under_prefix {pre tail : List Kind} {t : Ty}
    (h : F1.HasKind (pre ++ unary :: tail) t .star) :
    Omega.Conv (t.subst (liftSubN pre.length etaSub)) t := by
  let n := ConversionKeys.key (F1.Embedding.hasKind_embed h)
  have kn : F1.HasKind (pre ++ unary :: tail) n.val .star :=
    (F1.conv_wellKinded (ConversionReflection.key_in_f1 h)).2
  exact (Rigid.raw_sub n.property.2 _).trans
    ((normal_proper n.val kn n.property.1
      (not_abs kn) (not_distinguished_var (pre := pre) kn)).trans n.property.2.sym)

theorem in_place {tail : List Kind} {t : Ty}
    (h : F1.HasKind (unary :: tail) t .star) : Omega.Conv (t.subst etaSub) t :=
  under_prefix (pre := []) h

/-! The same declaration is retained in a binder: this is the form used when
the distinguished `S` is itself the first source slot and all ambient variables
remain available. -/
theorem in_place_explicit {tail : List Kind} {t : Ty}
    (h : F1.HasKind (unary :: tail) t .star) :
    Omega.Conv
      (t.subst (fun | 0 => etaExpansion | i + 1 => .var (i + 1))) t := by
  change Omega.Conv (t.subst etaSub) t
  exact in_place h

private abbrev bareS : Ty := .var 0

theorem bare_s_kind : F1.HasKind [unary] bareS unary := .var rfl

theorem eta_bare_s_kind : F1.HasKind [unary] etaExpansion unary := by
  apply F1.HasKind.abs
  exact .app (.var rfl) (.var rfl)

/-- Boundary control: eta expansion does not make the bare unary constructor
convertible.  Proper types only use the constructor at proper result kind. -/
theorem bare_s_not_convertible :
    ¬ Omega.Conv bareS etaExpansion := by
  intro h
  obtain ⟨z, l, r⟩ := ConversionCore.convJoin h
  have left := ConversionNormal.normalStarEq (BetaNormal.var (n := 0)) l
  have right := ConversionNormal.normalStarEq
    ((ConversionKeys.isNormal_iff etaExpansion).mp rfl) r
  have ne : bareS ≠ etaExpansion := by decide
  exact ne (left.symm.trans right)

end FrontierResearch.Lowering.ProperEta
