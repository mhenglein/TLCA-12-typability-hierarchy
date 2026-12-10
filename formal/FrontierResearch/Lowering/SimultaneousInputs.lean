import FrontierResearch.Lowering.DomainHeads

/-! A list of unrestricted constructor inputs at first-order kinds can be
projected once, before choosing a proper observation. -/
namespace FrontierResearch.Lowering.SimultaneousInputs

open Problem5 Problem5.Omega ConversionCore ConversionKeys
open LocalKinding LocalProjection LocalSubstitution FiniteClients DomainHeads

/-- First-order kinding evidence for every position in an input list. -/
inductive FirstArguments (d : List Kind) : List Kind → List Ty → Prop where
  | nil : FirstArguments d [] []
  | cons : F1.HasKind d x k → FirstArguments d ks xs → FirstArguments d (k :: ks) (x :: xs)

/-- The simultaneous unrestricted inputs form a well-kinded substitution. -/
theorem valid (args : Arguments d ks xs) : Valid (ks ++ d) d (prefixSub xs) := by
  induction args with
  | nil => exact fun h => .var h
  | cons kx _ ih =>
    intro i k hi
    cases i with
    | zero => cases hi; exact kx
    | succ i => exact ih hi

/-- First-order inputs give a first-order substitution at each valid slot. -/
theorem first_valid (args : FirstArguments d ks xs) (h : (ks ++ d)[i]? = some k)
    (hk : F1.FirstKind k) : F1.HasKind d (prefixSub xs i) k := by
  induction args generalizing i k with
  | nil => exact .var h
  | cons kx _ ih =>
    cases i with
    | zero => cases h; exact kx
    | succ i => exact ih h hk

private theorem project_args (args : Arguments d ks xs)
    (low : F1.FirstContext ks) (ctx : F1.FirstContext d) :
    ∃ vs, FirstArguments d ks vs ∧
      ∀ {b}, (hb : HasKind (ks ++ d) b .star) →
        Conv ((project hb).subst (prefixSub vs)) (project (kind_subst hb (valid args))) := by
  induction args with
  | nil =>
    refine ⟨[], .nil, ?_⟩
    intro b hb
    change Conv ((project hb).subst Ty.var) _
    rw [tyIdentity]
    have eq : Conv b (b.subst (prefixSub [])) := (tyIdentity b).symm ▸ Conv.refl
    rw [project_conv hb (kind_subst hb (valid (.nil (d := d)))) eq]
    exact .refl
  | @cons x k tail xs kx args ih =>
    obtain ⟨hk, rest⟩ := low
    letI : F1.FirstKind k := hk
    obtain ⟨vs, good, allBodies⟩ := ih rest
    have kpx := project_kind kx
    rw [ExactLookup.context_cut ctx, LocalClasses.cut_first] at kpx
    refine ⟨project kx :: vs, .cons kpx good, ?_⟩
    intro b hb
    have partialBody := kind_subst hb (lift_valid (q := k) (valid args))
    have prior := allBodies (HasKind.all (k := k) hb)
    change Conv ((project (HasKind.all hb)).subst (prefixSub vs)) (project (HasKind.all partialBody)) at prior
    rw [project_all hb, project_all partialBody] at prior
    have dom := (NormalInversion.all_parts prior).2
    have step := LocalOrdinary.first_project_inst hk partialBody kx
    have equalType : Conv (instantiate (b.subst (liftSub (prefixSub xs))) x)
        (b.subst (prefixSub (x :: xs))) := (instantiate_prefix b x xs) ▸ Conv.refl
    have out := project_conv (kind_inst partialBody kx) (kind_subst hb (valid (.cons kx args))) equalType
    rw [← instantiate_prefix, ← out]
    exact (inst_congr dom .refl).trans step

/-- The same first-order inputs work for every proper first-order observation
of the original list, including observations that use several inputs together.
The original inputs may contain higher-order syntax. -/
theorem all_observations (args : Arguments d ks xs) (low : F1.FirstContext ks)
    (ctx : F1.FirstContext d) :
    ∃ vs, FirstArguments d ks vs ∧ ∀ {b t},
      F1.HasKind (ks ++ d) b .star → F1.HasKind d t .star →
      Conv (b.subst (prefixSub xs)) t → F1.Conv d .star (b.subst (prefixSub vs)) t := by
  obtain ⟨vs, good, allBodies⟩ := project_args args low ctx
  refine ⟨vs, good, ?_⟩
  intro b t kb kt cv
  apply ConversionReflection.reflect_conv (F1.Boundary.kind_subst kb (first_valid good)) kt
  let hb := F1.Embedding.hasKind_embed kb
  let ht := F1.Embedding.hasKind_embed kt
  have step := allBodies hb
  rw [LocalClasses.project_first kb, project_conv _ ht cv, LocalClasses.project_first kt] at step
  exact (Rigid.raw_sub (key hb).property.2 (prefixSub vs)).trans (step.trans (key ht).property.2.sym)

end FrontierResearch.Lowering.SimultaneousInputs
