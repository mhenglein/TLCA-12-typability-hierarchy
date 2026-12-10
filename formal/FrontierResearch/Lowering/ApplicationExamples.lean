import FrontierResearch.Lowering.FiniteApplication
import FrontierResearch.Lowering.AppliedIdentityBoundary

/-! An actual order-two operator is read at two different closed monomorphic
constructors. Both sides of the application f x instantiate a universal. -/
namespace FrontierResearch.Lowering.ApplicationExamples

open Problem5 Problem5.Omega ConversionKeys DomainHeads OpenObservations

private abbrev U := Rigid.unitTy
private abbrev square (t : Ty) := Ty.arr t t
private abbrev V := square U
private abbrev repeatBody := square (.var 0)
private abbrev unaryId := Ty.abs .star (.var 0)
private abbrev unaryDouble := Ty.abs .star repeatBody
private abbrev inValue := Ty.app (.var 0) unaryId
private abbrev outValue := Ty.app (.var 0) unaryDouble
private abbrev scheme := Ty.all Rigid.high
  (ApplicationForm.body [.star] [.star] repeatBody repeatBody [inValue] [outValue])
private abbrev demand (t : Ty) := Ty.arr (.arr (square t) U) (.arr U (square (square t)))
private abbrev atType (t : Ty) := Ty.abs Rigid.unary (.app (.var 0) t)

private theorem kU : F1.HasKind d U .star := .all (.arr (.var rfl) (.var rfl))
private theorem kDemand (kt : F1.HasKind d t .star) : F1.HasKind d (demand t) .star := by
  have k := F1.HasKind.arr kt kt
  exact .arr (.arr k kU) (.arr kU (.arr k k))

private theorem input : Arguments [Rigid.high] [.star] [inValue] :=
  .cons (.app (.var rfl) (.abs (.var rfl))) .nil
private theorem output : Arguments [Rigid.high] [.star] [outValue] :=
  .cons (.app (.var rfl) (.abs (.arr (.var rfl) (.var rfl)))) .nil

/-- A single higher-order declaration types the expanded raw term. -/
theorem source : HasType [] [] (F1.Q010.numeral 1) scheme :=
  .gen (ApplicationForm.build (.arr (.var rfl) (.var rfl)) (.arr (.var rfl) (.var rfl)) input output)

private theorem at_call (kt : F1.HasKind [] t .star) :
    HasType [] [scheme] (.var 0) (demand t) := by
  have kArg : HasKind [] (atType t) Rigid.high :=
    .abs (.app (.var rfl) (F1.Embedding.hasKind_embed (Shared.closed_kind kt)))
  have v := HasType.var (i := 0) (g := [scheme]) rfl (LocalKinding.proper source)
  have reduce : Conv (instantiate
      (ApplicationForm.body [.star] [.star] repeatBody repeatBody [inValue] [outValue])
      (atType t)) (demand t) := by
    change Conv (Ty.arr
      (.arr (square (.app (atType t) unaryId)) U)
      (.arr U (square (.app (atType t) unaryDouble)))) (demand t)
    have appAt (arg : Ty) : Conv (.app (atType t) arg) (.app arg t) := by
      have cv : Conv (.app (atType t) arg) (instantiate (.app (.var 0) t) arg) := .beta
      change Conv _ (.app arg (instantiate t arg)) at cv
      rw [show instantiate t arg = t from Shared.closed_sub kt _] at cv
      exact cv
    have left : Conv (.app (atType t) unaryId) t := (appAt _).trans .beta
    have right : Conv (.app (atType t) unaryDouble) (square t) := (appAt _).trans .beta
    exact .arr (.arr (.arr left left) .refl) (.arr .refl (.arr right right))
  exact .conv (.inst v kArg) reduce (F1.Embedding.hasKind_embed (kDemand kt))

/-- Both callers are real. Their retained domains have closed inhabitants,
and neither complete request can supply the other by a variable lookup. -/
theorem two_calls :
    HasType [] [scheme] (.var 0) (demand U) ∧ HasType [] [scheme] (.var 0) (demand V) ∧
    F1.HasType [] [] (.lam Term.identity) (.arr (square U) U) ∧
    F1.HasType [] [] (.lam Term.identity) (.arr (square V) U) ∧
    F1.HasType [] [] Term.identity U ∧
    (¬ HasType [] [demand U] (.var 0) (demand V)) ∧
    (¬ HasType [] [demand V] (.var 0) (demand U)) := by
  have ku : F1.HasKind [] U .star := kU
  have kv := F1.HasKind.arr ku ku
  have constant {t : Ty} (kt : F1.HasKind [] t .star) :
      F1.HasType [] [] (.lam Term.identity) (.arr (square t) U) :=
    .lam (.arr kt kt) (.gen (.lam (.var rfl) (.var rfl (.var rfl))))
  have different : ¬ Conv (demand U) (demand V) := fun cv =>
    (by decide : demand U ≠ demand V) (ObserverPairs.same_normal
      ((isNormal_iff _).1 (by decide)) ((isNormal_iff _).1 (by decide)) cv)
  exact ⟨at_call ku,at_call kv,constant ku,constant kv,
    F1.polymorphicIdentity,fun v => different (SharedLookupExamples.arrow_lookup v),
    fun v => different (SharedLookupExamples.arrow_lookup v).sym⟩

/-- The source of these requests meets the direct-family hypothesis. -/
theorem finite_calls : FiniteSharing.Serves (F1.Q010.numeral 1) scheme := by
  intro n
  exact FiniteApplication.direct_family (LocalKinding.proper source) (outer := [Rigid.high])
    (.refl (a := scheme)) input output

private abbrev computed := Term.app Term.identity (F1.Q010.numeral 1)
private abbrev client := IdentityClientTraces.twoUseBody
private abbrev result := Ty.arr (.arr (demand U) (.arr (demand V) V)) V

/-- The unreduced program (λe.λk.k e e) (I (λf.λx.f x)) keeps its result
type. The two occurrences of e get different types from the same declaration. -/
theorem whole_program : ∃ p, F1.HasType [] [] computed p ∧
    F1.HasType [] [p] client result ∧ F1.HasType [] [] (.app (.lam client) computed) result := by
  have ka := LocalKinding.proper source
  have cp : HasType [] [] computed scheme := .app (.lam ka (.var rfl ka)) source
  have path : LinearExpansion.LinearSteps computed (F1.Q010.numeral 1) :=
    .cons (.beta (.var 0) _ (by decide)) (.refl _)
  have kv := F1.HasKind.arr (d := []) kU kU
  obtain ⟨v,cover⟩ := IdentityClientTraces.two_uses ka (kDemand kU) (kDemand kv) kv
    two_calls.1 two_calls.2.1
  exact FiniteApplication.application path cp (outer := [Rigid.high]) (.refl (a := scheme))
    input output v cover trivial

end FrontierResearch.Lowering.ApplicationExamples
