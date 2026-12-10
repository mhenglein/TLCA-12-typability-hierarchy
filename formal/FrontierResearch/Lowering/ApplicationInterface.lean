import FrontierResearch.Lowering.ApplicationForm
import FrontierResearch.Lowering.SimultaneousInputs
import FrontierResearch.Lowering.VaryingInput

/-! Independent input projection for an application interface.

Two templates may use different first-order prefixes and different source
argument lists.  The conversion between their original instances is projected
without asking for an F₁ type for any intermediate Fω constructor. -/
namespace FrontierResearch.Lowering.ApplicationInterface

open Problem5 Problem5.Omega ConversionCore ConversionNormal ConversionKeys
open FiniteClients OpenObservations DomainHeads LocalKinding LocalProjection LocalClasses
  SimultaneousInputs

/-- For two actual argument lists, one pair of first-order replacements
preserves every equality of proper instances of first-order templates.
Both replacements are fixed before the templates are chosen. -/
theorem uniform_pairs
    (args₁ : Arguments d ks xs) (args₂ : Arguments d ls ys)
    (low₁ : F1.FirstContext ks) (low₂ : F1.FirstContext ls)
    (ctx : F1.FirstContext d) :
    ∃ vs ws, FirstArguments d ks vs ∧ FirstArguments d ls ws ∧
      ∀ {b c : Ty}, F1.HasKind (ks ++ d) b .star →
        F1.HasKind (ls ++ d) c .star →
        Conv (b.subst (prefixSub xs)) (c.subst (prefixSub ys)) →
        F1.Conv d .star (b.subst (prefixSub vs)) (c.subst (prefixSub ws)) := by
  obtain ⟨vs, kv, observeB⟩ := project_args args₁ low₁ ctx
  obtain ⟨ws, kw, observeC⟩ := project_args args₂ low₂ ctx
  refine ⟨vs, ws, kv, kw, ?_⟩
  intro b c hb hc eq
  have kb : F1.HasKind d (b.subst (prefixSub vs)) .star :=
    F1.Boundary.kind_subst hb (fun {i k} h hk => first_valid kv h hk)
  have kc : F1.HasKind d (c.subst (prefixSub ws)) .star :=
    F1.Boundary.kind_subst hc (fun {i k} h hk => first_valid kw h hk)
  have bΩ := F1.Embedding.hasKind_embed hb
  have cΩ := F1.Embedding.hasKind_embed hc
  have bInst := kind_subst bΩ (valid args₁)
  have cInst := kind_subst cΩ (valid args₂)
  have projectedEq : project bInst = project cInst :=
    project_conv bInst cInst eq
  have observedB := observeB bΩ
  have observedC := observeC cΩ
  have projectedInstances :
      Conv ((project bΩ).subst (prefixSub vs))
        ((project cΩ).subst (prefixSub ws)) := by
    rw [LocalClasses.project_first hb] at observedB ⊢
    rw [LocalClasses.project_first hc] at observedC ⊢
    rw [← projectedEq] at observedC
    exact observedB.trans observedC.sym
  have restoreB :
      Conv (b.subst (prefixSub vs))
        ((project bΩ).subst (prefixSub vs)) := by
    rw [LocalClasses.project_first hb]
    exact Rigid.raw_sub (key bΩ).property.2 (prefixSub vs)
  have restoreC :
      Conv (c.subst (prefixSub ws))
        ((project cΩ).subst (prefixSub ws)) := by
    rw [LocalClasses.project_first hc]
    exact Rigid.raw_sub (key cΩ).property.2 (prefixSub ws)
  apply ConversionReflection.reflect_conv kb kc
  exact restoreB.trans (projectedInstances.trans restoreC.sym)

/-- Apply the uniform projections to a specified pair of templates. -/
theorem project_pair
    (args₁ : Arguments d ks xs) (args₂ : Arguments d ls ys)
    (low₁ : F1.FirstContext ks) (low₂ : F1.FirstContext ls)
    (ctx : F1.FirstContext d)
    (b : Ty) (c : Ty)
    (hb : F1.HasKind (ks ++ d) b .star)
    (hc : F1.HasKind (ls ++ d) c .star)
    (eq : Conv (b.subst (prefixSub xs)) (c.subst (prefixSub ys))) :
    ∃ vs ws, FirstArguments d ks vs ∧ FirstArguments d ls ws ∧
      F1.Conv d .star
        (b.subst (prefixSub vs)) (c.subst (prefixSub ws)) := by
  obtain ⟨vs, ws, kv, kw, all⟩ := uniform_pairs args₁ args₂ low₁ low₂ ctx
  exact ⟨vs, ws, kv, kw, all hb hc eq⟩

/-- The same result with the unrestricted common intermediate made explicit.
No kinding or F₁ endpoint is required for `middle`; it is used only to form
the conversion between the two original instances. -/
theorem project_pair_via
    (args₁ : Arguments d ks xs) (args₂ : Arguments d ls ys)
    (low₁ : F1.FirstContext ks) (low₂ : F1.FirstContext ls)
    (ctx : F1.FirstContext d)
    (b : Ty) (c : Ty) (middle : Ty)
    (hb : F1.HasKind (ks ++ d) b .star)
    (hc : F1.HasKind (ls ++ d) c .star)
    (left : Conv (b.subst (prefixSub xs)) middle)
    (right : Conv (c.subst (prefixSub ys)) middle) :
    ∃ vs ws, FirstArguments d ks vs ∧ FirstArguments d ls ws ∧
      F1.Conv d .star
        (b.subst (prefixSub vs)) (c.subst (prefixSub ws)) := by
  exact project_pair args₁ args₂ low₁ low₂ ctx b c hb hc (left.trans right.sym)

/-! A small control with different binder arrays.  The first template has one
ordinary binder and the second has none; their original instances are the same
closed proper type. -/
private abbrev U : Ty := .all .star (.arr (.var 0) (.var 0))

private theorem uKind : F1.HasKind [] U .star :=
  .all (.arr (.var rfl) (.var rfl))

private theorem oneArgument : Arguments [] [.star] [U] :=
  .cons (F1.Embedding.hasKind_embed uKind) .nil

private theorem oneFirstArgument : FirstArguments [] [.star] [U] :=
  .cons uKind .nil

theorem different_prefix_control :
    ∃ vs ws, FirstArguments [] [.star] vs ∧ FirstArguments [] [] ws ∧
      F1.Conv [] .star
        ((.var 0 : Ty).subst (prefixSub vs)) (U.subst (prefixSub ws)) := by
  obtain ⟨vs, ws, kv, kw, eq⟩ := project_pair_via
    oneArgument (Arguments.nil (d := []))
    (⟨inferInstance, trivial⟩) trivial trivial
    (.var 0) U U (.var rfl) uKind
    (by
      change Conv U (U.subst Ty.var)
      rw [tyIdentity]
      exact .refl)
    (by exact .refl)
  exact ⟨vs, ws, kv, kw, eq⟩

/-! A used higher-order input control.  `hidden` contains a visible high-kind
forall, has no F₁-convertible representative, and nevertheless participates in
an original typed lookup whose endpoint is first-order. -/
namespace HigherOrderInputControl

open QuantifiedDomain VaryingInput

private abbrev κ := Rigid.unary
private abbrev IU := Rigid.unitTy
private abbrev endo (t : Ty) := Ty.arr t t
private abbrev live :=
  Ty.abs .star (.app (.abs Rigid.high (endo (.var 1))) (.abs κ IU))
private abbrev hidden := Ty.abs .star (.all Rigid.high (endo (.var 1)))
private abbrev observe := endo (.app (.var 0) IU)
private abbrev tOne := Ty.arr (.all κ observe) (endo (endo IU))
private abbrev tTwo := Ty.arr (.all κ IU) IU

private theorem ku : F1.HasKind d IU .star :=
  .all (.arr (.var rfl) (.var rfl))

private theorem ko : F1.HasKind [κ] observe .star := by
  let t : F1.HasKind [κ] (.app (.var 0) IU) .star := .app (.var rfl) ku
  exact .arr t t

private theorem kOne : F1.HasKind [] tOne .star :=
  .arr (.all ko) (.arr (.arr ku ku) (.arr ku ku))

private theorem kTwo : F1.HasKind [] tTwo .star := .arr (.all ku) ku

private theorem liveKind : HasKind [] live κ :=
  .abs (.app (.abs (.arr (.var rfl) (.var rfl)))
    (.abs (F1.Embedding.hasKind_embed ku)))

private theorem hiddenKind : HasKind [] hidden κ :=
  .abs (.all (.arr (.var rfl) (.var rfl)))

private theorem hidden_not_first (h : F1.HasKind [] hidden κ) : False := by
  cases h with
  | abs b =>
    cases b with
    | all _ => exact F1.not_firstKind_order_two inferInstance

theorem hidden_no_f1_representative :
    ∀ c, F1.HasKind [] c κ → ¬ Conv hidden c := by
  intro c kc cv
  have same := LocalKinding.key_of_normal (F1.Embedding.hasKind_embed kc)
    (show BetaNormal hidden from .abs (.all (.arr .var .var))) cv.sym
  have out := (F1.conv_wellKinded (ConversionReflection.key_in_f1 kc)).2
  rw [same] at out
  exact hidden_not_first out

private theorem reachesOne : Conv (requestType κ observe live) tOne := by
  have run : Conv (.app live IU) (endo IU) := .trans .beta .beta
  exact .arr .refl (.arr run run)

private theorem useOne : HasType [] [source κ] (.var 0) tOne :=
  .conv (source_instance liveKind ko) reachesOne (F1.Embedding.hasKind_embed kOne)

private theorem useTwo : HasType [] [source κ] (.var 0) tTwo :=
  .conv (source_instance hiddenKind (b := IU) ku) .refl
    (F1.Embedding.hasKind_embed kTwo)

/-- Both original lookups use the same source.  One uses the non-normal input;
the other genuinely uses `hidden`, whose visible high forall has no F₁ peer. -/
theorem used_high_intermediate :
    HasType [] [] Term.identity (source κ) ∧
    HasType [] [source κ] (.var 0) tOne ∧
    HasType [] [source κ] (.var 0) tTwo ∧
    F1.HasKind [] tOne .star ∧ F1.HasKind [] tTwo .star ∧
    (∀ c, F1.HasKind [] c κ → ¬ Conv hidden c) := by
  exact ⟨source_identity κ, useOne, useTwo, kOne, kTwo,
    hidden_no_f1_representative⟩

end HigherOrderInputControl

end FrontierResearch.Lowering.ApplicationInterface
