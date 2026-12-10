import FrontierResearch.Lowering.IndependentProbes
import FrontierResearch.Lowering.ConstructorExamples
import FrontierResearch.Lowering.ConstructorInterpolation

/-! Both orientations occur in real typings. A higher-order declaration
supplies two incomparable first-order requests in the same raw program. -/
namespace FrontierResearch.Lowering.IndependentProbeExamples
open Problem5 Problem5.Omega IndependentProbes OpenObservations
open ConstructorExamples (U V W square)
open UnaryProbe (idInput arrowInput)

private def forward (a b : Ty) := source a b (square a) (square b) a b (square a) (square b)
private def backward (a b : Ty) := source (square a) (square b) a b (square a) (square b) (square a) (square b)

private theorem kId : HasKind ctx idInput Rigid.unary := .abs (.var rfl)
private theorem kDup : HasKind ctx arrowInput Rigid.unary := .abs (.arr (.var rfl) (.var rfl))
private theorem ku : F1.HasKind ctx U .star := .all (.arr (.var rfl) (.var rfl))

private theorem agree (t : Ty) : Conv (.app arrowInput t) (.app idInput (square t)) :=
  (show Conv (.app arrowInput t) (square t) from .beta).trans
    (show Conv (.app idInput (square t)) (square t) from .beta).sym

private theorem forward_kind (ha : HasKind ctx a .star) (hb : HasKind ctx b .star) :
    HasKind ctx (forward a b) .star :=
  source_kind ha hb (.arr ha ha) (.arr hb hb) ha hb (.arr ha ha) (.arr hb hb)

private theorem forward_typed (ha : HasKind ctx a .star) (hb : HasKind ctx b .star) :
    HasType ctx [] (F1.Q010.numeral 1) (forward a b) :=
  (source_iff (forward_kind ha hb)).mpr
    ⟨arrowInput,idInput,kDup,kId,agree a,agree b,.beta,.beta⟩

private theorem backward_typed (ha : HasKind ctx a .star) (hb : HasKind ctx b .star) :
    HasType ctx [] (F1.Q010.numeral 1) (backward a b) :=
  (source_iff (source_kind (.arr ha ha) (.arr hb hb) ha hb (.arr ha ha) (.arr hb hb)
    (.arr ha ha) (.arr hb hb))).mpr
    ⟨idInput,arrowInput,kId,kDup,(agree a).sym,(agree b).sym,.beta,.beta⟩

/-- Duplication maps U,V to V,W. No closed unary constructor takes V,W
back to U,V. Interchanging the independently quantified probes therefore
gives examples displaying the two opposite directions. -/
theorem strict_orientations :
    HasType [] [] (F1.Q010.numeral 1) (forward U V) ∧
    HasType [] [] (F1.Q010.numeral 1) (backward U V) ∧
    (∃ k, HasKind [] k Rigid.unary ∧ Conv (.app k U) V ∧ Conv (.app k V) W) ∧
    ¬ ∃ k, HasKind [] k Rigid.unary ∧ Conv (.app k V) U ∧ Conv (.app k W) V := by
  have ka := F1.Embedding.hasKind_embed (d := []) ku
  refine ⟨forward_typed ka (.arr ka ka), backward_typed ka (.arr ka ka),
    ⟨arrowInput,kDup,.beta,.beta⟩,?_⟩
  rintro ⟨k,kk,atV,atW⟩
  exact NormalInversion.arrow_not_all (ConstructorInterpolation.mixed_head_interpolation_iff.mp
    ⟨k,kk,atV,atW⟩).1

private abbrev hId := Ty.app (.var 0) idInput
private abbrev hDup := Ty.app (.var 0) arrowInput

/-- H has order two and sees just the closed monomorphic identity and
duplication. The two term operands have separate unary quantifiers. -/
def scheme := Ty.all Rigid.high (forward hId hDup)
def demand (t : Ty) := forward t (square t)

theorem original : HasType [] [] (F1.Q010.numeral 1) scheme := by
  have h : HasKind [Rigid.high] (.var 0) Rigid.high := .var rfl
  exact .gen (forward_typed (.app h kId) (.app h kDup))

theorem demand_kind (kt : F1.HasKind [] t .star) : F1.HasKind [] (demand t) .star := by
  have kv := F1.HasKind.arr kt kt
  have kw := F1.HasKind.arr kv kv
  exact source_first_kind kt kv kv kw kt kv kv kw

/-- Evaluating H at a proper t is a genuine Fω caller of the high source. -/
theorem caller (kt : F1.HasKind [] t .star) : HasType [] [scheme] (.var 0) (demand t) := by
  let h := Ty.abs Rigid.unary (.app (.var 0) t)
  have kh : HasKind [] h Rigid.high :=
    .abs (.app (.var rfl) (F1.Embedding.hasKind_embed (Shared.closed_kind kt)))
  have atT (g : Ty) : Conv (.app h g) (.app g t) := by
    have ev : Conv (.app h g) (instantiate (.app (.var 0) t) g) := .beta
    change Conv _ (.app g (instantiate t g)) at ev
    rwa [show instantiate t g = t from Shared.closed_sub kt _] at ev
  have l : Conv (.app h idInput) t := (atT idInput).trans .beta
  have r : Conv (.app h arrowInput) (square t) := (atT arrowInput).trans .beta
  have converted := source_congr l r (.arr l l) (.arr r r) l r (.arr l l) (.arr r r)
  exact .conv (.inst (.var (i := 0) rfl (LocalKinding.proper original)) kh)
    converted (F1.Embedding.hasKind_embed (demand_kind kt))

/-- The demands are incomparable even under Fω variable lookup. -/
theorem incomparable : (¬ HasType [] [demand U] (.var 0) (demand V)) ∧
    ¬ HasType [] [demand V] (.var 0) (demand U) := by
  have apart : ¬ Conv (demand U) (demand V) := fun eq =>
    (by decide : demand U ≠ demand V) (ObserverPairs.same_normal
      ((ConversionKeys.isNormal_iff _).1 (by decide))
      ((ConversionKeys.isNormal_iff _).1 (by decide)) eq)
  exact ⟨fun h => apart (SharedLookupExamples.arrow_lookup h),
    fun h => apart (SharedLookupExamples.arrow_lookup h).sym⟩

end FrontierResearch.Lowering.IndependentProbeExamples
