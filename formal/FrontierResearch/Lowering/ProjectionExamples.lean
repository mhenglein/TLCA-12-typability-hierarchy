import FrontierResearch.Lowering.ProjectionRows
import FrontierResearch.Lowering.IdentityClientTraces
import FrontierResearch.Lowering.SharedLookupExamples

/-! A shared higher-order declaration for K, with a genuine middle binder
and two incomparable, inhabited first-order observations. -/
namespace FrontierResearch.Lowering.ProjectionExamples

open Problem5 Problem5.Omega ConversionKeys OpenObservations

private abbrev U := Rigid.unitTy
private abbrev V := Ty.arr U U
private abbrev call (index : Nat) := Ty.app (.var index) (.abs .star (.var 0))
private abbrev source := Ty.all Rigid.high (.arr (call 0)
  (.all .star (.arr (.arr (.var 0) (call 1)) (call 1))))
private abbrev readAt (t : Ty) := Ty.abs Rigid.unary (.app (.var 0) t)
private abbrev demand (t : Ty) := Ty.arr t (.all .star (.arr (.arr (.var 0) t) t))

private theorem kU : F1.HasKind d U .star := .all (.arr (.var rfl) (.var rfl))
private theorem kV : F1.HasKind d V .star := .arr kU kU
private theorem kDemand (kt : F1.HasKind [] t .star) : F1.HasKind [] (demand t) .star :=
  .arr kt (.all (.arr (.arr (.var rfl) (Shared.closed_kind kt)) (Shared.closed_kind kt)))
private theorem kRead (kt : F1.HasKind [] t .star) : HasKind [] (readAt t) Rigid.high :=
  .abs (.app (.var rfl) (F1.Embedding.hasKind_embed (Shared.closed_kind kt)))

private theorem src : HasType [] [] Term.kestrel source := by
  have kx : HasKind [Rigid.high] (call 0) .star := .app (.var rfl) (.abs (.var rfl))
  have lifted : HasKind [.star,Rigid.high] (call 1) .star := .app (.var rfl) (.abs (.var rfl))
  exact .gen (.lam kx (.gen (.lam (.arr (.var rfl) lifted) (.var rfl lifted))))

private theorem calls : HasType [] [source] (.var 0) (demand U) ∧
    HasType [] [source] (.var 0) (demand V) := by
  have base := HasType.var (i := 0) (g := [source]) rfl (LocalKinding.proper src)
  exact ⟨.conv (.inst base (kRead kU)) (passes_conv 4 _) (F1.Embedding.hasKind_embed (kDemand kU)),
    .conv (.inst base (kRead kV)) (passes_conv 4 _) (F1.Embedding.hasKind_embed (kDemand kV))⟩

/-- Each occurrence of H receives the closed unary identity. Its two clients
read that constructor at different types. In ∀Y.(Y→T)→T the discarded
domain depends both on live Y and on the caller's retained type T. -/
theorem middle_calls : HasType [] [] Term.kestrel source ∧
    HasType [] [source] (.var 0) (demand U) ∧ HasType [] [source] (.var 0) (demand V) ∧
    F1.HasType [] [] Term.identity U ∧ F1.HasType [] [] Term.identity V ∧
    (¬ HasType [] [demand U] (.var 0) (demand V)) ∧ (¬ HasType [] [demand V] (.var 0) (demand U)) := by
  have diff : ¬ Conv (demand U) (demand V) := fun h =>
    (by decide : demand U ≠ demand V) (ObserverPairs.same_normal ((isNormal_iff _).1 (by decide))
      ((isNormal_iff _).1 (by decide)) h)
  exact ⟨src,calls.1,calls.2,F1.polymorphicIdentity,.lam kU (.var rfl kU),
    fun h => diff (SharedLookupExamples.arrow_lookup h),
    fun h => diff (SharedLookupExamples.arrow_lookup h).sym⟩

private abbrev highDomain := Ty.all Rigid.high U
private abbrev highType := Ty.arr U (.arr highDomain U)

private theorem highSource : HasType [] [] Term.kestrel highType :=
  .lam (F1.Embedding.hasKind_embed kU)
    (.lam (.all (F1.Embedding.hasKind_embed kU)) (.var rfl (F1.Embedding.hasKind_embed kU)))

/-- A high quantifier in the discarded domain stays visible to every
caller. Even though K ignores this term argument, no exact F₁ lookup exists. -/
theorem no_caller_at_high_domain (kt : F1.HasKind [] t .star) :
    ¬ HasType [] [highType] (.var 0) t := by
  intro use
  obtain ⟨ds,xs,_,R,_,args,_,kR,_,cr,_⟩ := ArrowRequests.extract (LocalKinding.proper highSource)
    (outer := []) (domain := U) (result := .arr highDomain U) .refl use kt
  cases args
  have second : Conv (.arr highDomain U) R := by
    simpa only [FiniteClients.prefixSub, ConversionCore.tyIdentity] using cr
  obtain ⟨_,_,ke,_,ce,_⟩ := DependentExtraction.arrow_parts_f1 kR second
  have bad := (ArrowRequests.first_prefix (as := [Rigid.high]) ke ce).1.1.ok
  simp [F1.firstKind] at bad

end FrontierResearch.Lowering.ProjectionExamples
