import FrontierResearch.Lowering.TraceCheck
import FrontierResearch.Lowering.OrdinaryClient
import FrontierResearch.Lowering.RawRules

/-! Even with one high binder at one closed monomorphic input, a closed
table at every kind can lose an ordinary F₁ application to a local type. -/
namespace FrontierResearch.Lowering.OpenFirstOrder

open Problem5 Problem5.Omega OmegaTrace ProducersSyntax SourceForms TraceLowering TraceCheck

private theorem misses_bound_argument (o : Observation Rigid.unary) :
    o.apply (.var 0) ≠ .app (.var 0) (.var 1) := by
  cases o with
  | arg a ha rest =>
    cases rest
    intro e
    obtain rfl := (Ty.app.inj e).2
    cases ha with | var h => simp at h

/-- The cause is the ordinary subexpression g X, where X is an outer binder. -/
theorem leaf_outside (p : Policy) : ¬ Fits p [] RawRules.closedLeaf := by
  rintro ⟨t, ht, eq⟩
  obtain ⟨_, left, right⟩ := ConversionCore.convJoin eq
  have e := (ConversionNormal.normalStarEq RawRules.closedLeaf_normal left).symm.trans
    (ConversionNormal.normalStarEq (shape_normal ht) right)
  have h := (matches_iff p [] _).mpr (e ▸ ht)
  change (isShape p [Rigid.unary,.star] (.app (.var 0) (.var 1)) && _) = true at h
  have head := (Bool.and_eq_true_iff.mp h).1
  change decide (∃ i, (p.obs Rigid.unary i).apply (.var 0) = .app (.var 0) (.var 1)) = true at head
  obtain ⟨i, hi⟩ := of_decide_eq_true head
  exact misses_bound_argument _ hi

def subject : Term := .lam (.lam (.app (.var 0) (.var 1)))
private abbrev u := Rigid.unitTy
private abbrev v := Ty.arr u u
private abbrev idCon := Ty.abs .star (.var 0)
private abbrev highConst := Ty.abs Rigid.unary u
private abbrev s := Representability.quantified

private theorem sk : HasKind [] s .star :=
  .all (.arr (.app (.var rfl) (.abs (.var rfl))) (.app (.var rfl) (.abs (.var rfl))))
private theorem uk : F1.HasKind d u .star := .all (.arr (.var rfl) (.var rfl))
private theorem vk : F1.HasKind d v .star := .arr uk uk
private theorem ik : F1.HasKind d idCon Rigid.unary := .abs (.var rfl)

/-- x has S = ∀H.H I → H I. Instantiating it at λg.U gives x the type V = U → U.
The other declaration y : ∀X.∀g.g X → g X is used at X = V and g = I. -/
private def body : Trace [] [s] (.lam (.app (.var 0) (.var 1))) (.arr RawRules.closedLeaf v) := by
  have w := F1.Embedding.hasKind_embed (d := []) vk
  have f : HasKind [] highConst Rigid.high := .abs (F1.Embedding.hasKind_embed uk)
  have x : Trace [] [RawRules.closedLeaf,s] (.var 1) s := .var rfl sk
  have arg : Trace [] [RawRules.closedLeaf,s] (.var 1) v :=
    .conv (.inst x f) (.arr .beta .beta) w
  have y : Trace [] [RawRules.closedLeaf,s] (.var 0) RawRules.closedLeaf := .var rfl RawRules.closedLeaf_omega_kind
  have use : Trace [] [RawRules.closedLeaf,s] (.var 0) (.arr (.app idCon v) (.app idCon v)) :=
    .inst (.inst y w) (F1.Embedding.hasKind_embed ik)
  exact .lam RawRules.closedLeaf_omega_kind (.app (.conv use (.arr .beta .beta) (.arr w w)) arg)

def raw : Trace [] [] subject (.arr s (.arr RawRules.closedLeaf v)) := .lam sk body

theorem rejected (p : Policy) : ¬ Admissible p raw := fun h => leaf_outside p h.2.1

/-- Retain y's first-order declaration literally. The first-order type for x
is U, instantiated at U so the same argument still has V. -/
theorem target : F1.HasType [] [] subject (.arr u (.arr RawRules.closedLeaf v)) := by
  have x : F1.HasType [] [RawRules.closedLeaf,u] (.var 1) u := .var rfl uk
  have arg : F1.HasType [] [RawRules.closedLeaf,u] (.var 1) v := .inst x uk
  have y : F1.HasType [] [RawRules.closedLeaf,u] (.var 0) RawRules.closedLeaf := .var rfl RawRules.closedLeaf_kind
  have use : F1.HasType [] [RawRules.closedLeaf,u] (.var 0) (.arr (.app idCon v) (.app idCon v)) :=
    .inst (.inst y vk) ik
  have step : F1.Conv [] .star (.app idCon v) v := .beta (.var rfl) vk vk
  exact .lam uk (.lam RawRules.closedLeaf_kind (.app (.conv use (.arr step step) (.arr vk vk)) arg))

/-- The general mixed-client rule accepts precisely this raw body, including
the first-order declaration that rules out every shared finite-input policy. -/
theorem target_via_client : F1.HasType [] [] subject (.arr u (.arr RawRules.closedLeaf v)) := by
  have h : OrdinaryClient.Matches idCon Shared.functionPattern 0 body :=
    .lam _ (by decide) (.app
      (.conv _ _ (by decide) (.inst _ (by decide) (.inst _ (by decide) (.var _ _ (by decide) (by decide)))))
      (.use _ _ _ _ _ (by decide)))
  exact OrdinaryClient.close_shared (F1.Embedding.hasKind_embed (d := []) ik) h

end FrontierResearch.Lowering.OpenFirstOrder
