import FrontierResearch.Lowering.QuantifiedClients
import FrontierResearch.Lowering.ExactLookup

/-! A result-dependent source for Q080.

The outer constructor `J` maps the result-side variable's kind to the
argument kind.  After `H` is supplied, the identity can instantiate its
argument at `J Y`; this is the source of the dependent request below.
-/
namespace FrontierResearch.Lowering.DependentExtraction

open Problem5 Problem5.Omega ConversionCore ConversionNormal ConversionKeys
open LocalProjection LocalClasses LocalOrdinary
open OpenObservations QuantifiedDomain

/-- The fixed Fω declaration used in Q080. -/
def source (δ κ : Kind) : Ty :=
  .all (.arr δ κ)
    (.all (.arr κ .star)
      (.arr
        (.all κ (.app (.var 1) (.var 0)))
        (.all δ (.app (.var 1) (.app (.var 2) (.var 0))))))

/-- A first-order request after choosing `H G = b` and `J Y = v`.

`b` is scoped by `κ :: ds`; `v` is scoped by `δ :: ds`.
-/
def request (δ κ : Kind) (b v : Ty) : Ty :=
  .arr (.all κ b) (.all δ (instantiate (b.rename (upRen Nat.succ)) v))

/-- The identity inhabits the result-dependent source declaration. -/
theorem source_identity (δ κ : Kind) :
    HasType [] [] Term.identity (source δ κ) := by
  have dom :
      HasKind [.arr κ .star, .arr δ κ]
        (.all κ (.app (.var 1) (.var 0))) .star :=
    .all (.app (.var rfl) (.var rfl))
  apply HasType.gen
  apply HasType.gen
  apply HasType.lam dom
  apply HasType.gen
  have domY :
      HasKind [δ, .arr κ .star, .arr δ κ]
        (.all κ (.app (.var 2) (.var 0))) .star :=
    .all (.app (.var rfl) (.var rfl))
  have jY :
      HasKind [δ, .arr κ .star, .arr δ κ]
        (.app (.var 2) (.var 0)) κ :=
    .app (.var rfl) (.var rfl)
  exact .inst (.var (d := [δ, .arr κ .star, .arr δ κ]) rfl domY) jY

private theorem shifted_body {δ κ : Kind} {ds : List Kind} {b : Ty}
    (hb : F1.HasKind (κ :: ds) b .star) :
    F1.HasKind (κ :: δ :: ds) (b.rename (upRen Nat.succ)) .star := by
  apply F1.Boundary.kind_rename hb
  intro i q lookup
  cases i <;> exact lookup

/-- The dependent request is a proper F₁ type in its recorded context. -/
theorem request_kind [F1.FirstKind δ] [F1.FirstKind κ]
    {ds : List Kind} {b v : Ty}
    (hb : F1.HasKind (κ :: ds) b .star)
    (hv : F1.HasKind (δ :: ds) v κ) :
    F1.HasKind ds (request δ κ b v) .star := by
  have body := shifted_body (δ := δ) hb
  exact .arr (.all hb) (.all (F1.Boundary.kind_instantiate body hv))

/-- A single unrestricted input can be replaced by one first-order input for
every first-order observation of it.  The body and endpoint may contain
arbitrary syntax; only the input kind is required to be first-order. -/
theorem one_input_for_all_observations [F1.FirstKind k]
    (first : F1.FirstContext d) (arg : HasKind d w k) :
    ∃ v, F1.HasKind d v k ∧ ∀ {b t : Ty},
      F1.HasKind (k :: d) b .star →
      F1.HasKind d t .star →
      Conv (instantiate b w) t →
      F1.Conv d .star (instantiate b v) t := by
  have kv := project_kind arg
  rw [ExactLookup.context_cut first, LocalClasses.cut_first] at kv
  refine ⟨project arg, kv, ?_⟩
  intro b t body result eq
  apply ConversionReflection.reflect_conv
    (F1.Boundary.kind_instantiate body kv) result
  let hb := F1.Embedding.hasKind_embed body
  let ht := F1.Embedding.hasKind_embed result
  have step := LocalOrdinary.first_project_inst inferInstance hb arg
  rw [LocalClasses.project_first body,
    LocalProjection.project_conv _ ht eq,
    LocalClasses.project_first result] at step
  exact (LocalKinding.inst_congr (ConversionKeys.key hb).property.2 .refl).trans
    (step.trans (ConversionKeys.key ht).property.2.sym)

end FrontierResearch.Lowering.DependentExtraction
