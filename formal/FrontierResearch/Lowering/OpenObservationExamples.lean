import FrontierResearch.Lowering.ObservationBody
import FrontierResearch.Lowering.SharedLookupExamples

/-! Two closed, incomparable requests share one source declaration. Its first
input depends on a bound type and its second contains a universal. They can
become equal later. A second control shows why convertible leaves must share a slot. -/
namespace FrontierResearch.Lowering.OpenObservationExamples

open Problem5 Problem5.Omega ConversionNormal ObserverPairs NormalSpine
open OpenObservations ObservationBody LookupNormalForm OmegaTrace

private abbrev U := Rigid.unitTy
private abbrev X := Ty.arr U U
private abbrev endo (s : Ty) := Ty.arr s s

private abbrev observed (u : Ty) := Ty.app (.var 0) u
private abbrev variableInput := Ty.abs .star (.var 2)
private abbrev fixedInput := Ty.abs .star U
private abbrev openArrow := Ty.arr (observed variableInput) (observed fixedInput)
private abbrev source := Ty.all .star (.all Rigid.high (endo openArrow))
private abbrev target := Ty.all .star (.all .star (endo (.arr (.var 0) (.var 1))))
private abbrev output (t : Ty) := endo (.arr t U)

private theorem ku : F1.HasKind d U .star := .all (.arr (.var rfl) (.var rfl))
private theorem ksource : HasKind [] source .star := by
  have kz : HasKind [Rigid.high, .star] (observed variableInput) .star :=
    .app (.var rfl) (.abs (.var rfl))
  have kc : HasKind [Rigid.high, .star] (observed fixedInput) .star :=
    .app (.var rfl) (.abs (F1.Embedding.hasKind_embed ku))
  exact .all (.all (.arr (.arr kz kc) (.arr kz kc)))

private theorem source_identity : HasType [] [] Term.identity source := by
  have ka := LocalTrace.left (LocalTrace.unAll (LocalTrace.unAll ksource))
  exact .gen (.gen (.lam ka (.var rfl ka)))

private def pick : Bool → Ty
  | false => X
  | true => U

private def request (z : Bool) : Trace [] [source] (.var 0) (output (pick z)) := by
  have kpick : F1.HasKind [] (pick z) .star := by
    cases z with | false => exact .arr ku ku | true => exact ku
  have kread : HasKind [] (.abs Rigid.unary (.app (.var 0) U)) Rigid.high :=
    .abs (.app (.var rfl) (F1.Embedding.hasKind_embed ku))
  let callee := Trace.var (i := 0) (g := [source]) rfl ksource
  let inst := Trace.inst (Trace.inst callee (F1.Embedding.hasKind_embed kpick)) kread
  have kt : F1.HasKind [] (.arr (pick z) U) .star := .arr kpick ku
  apply Trace.conv inst _ (F1.Embedding.hasKind_embed (.arr kt kt))
  cases z <;> exact .arr (.arr (.trans .beta .beta) (.trans .beta .beta))
    (.arr (.trans .beta .beta) (.trans .beta .beta))

open SharedLookupExamples (arrow_lookup)

/-- First instantiate Z at U, then at U→U. Both calls select H = λG.G U.
Only the first identifies the observations. Neither requested result can
serve as the declaration for the other, even in Fω. -/
theorem dependent_requests :
    HasType [] [] Term.identity source ∧
    candidate ksource = some target ∧
    instantiate (.abs .star (.var 1)) U = Ty.abs .star U ∧
    instantiate (.abs .star (.var 1)) X ≠ Ty.abs .star U ∧
    F1.HasType [] [] Term.identity target ∧
    AnchoredConsumer.highCount (request true) = 1 ∧ AnchoredConsumer.highCount (request false) = 1 ∧
    HasType [] [source] (.var 0) (output U) ∧ HasType [] [source] (.var 0) (output X) ∧
    (¬ HasType [] [output U] (.var 0) (output X)) ∧ (¬ HasType [] [output X] (.var 0) (output U)) ∧
    F1.HasType [] [target] (.var 0) (output U) ∧ F1.HasType [] [target] (.var 0) (output X) := by
  have nu : BetaNormal U := .all (.arr .var .var)
  have nz : BetaNormal (observed variableInput) := .app .var (.abs .var) (by intro _ _ h; cases h)
  have nc : BetaNormal (observed fixedInput) := .app .var (.abs nu) (by intro _ _ h; cases h)
  have nb : BetaNormal openArrow := .arr nz nc
  have accepted : candidate ksource = some target := by
    unfold candidate
    rw [LocalKinding.key_of_normal ksource (.all (.all (.arr nb nb))) .refl]
    decide
  have mod : F1.HasKind [.star,.star] (.arr (.var 0) (.var 1)) .star := .arr (.var rfl) (.var rfl)
  have supplier : F1.HasType [] [] Term.identity target := .gen (.gen (.lam mod (.var rfl mod)))
  obtain ⟨kp,old⟩ := recovers ksource accepted
  have exactUse {t : Ty} (kt : F1.HasKind [] t .star) (use : HasType [] [source] (.var 0) t) :
      F1.HasType [] [target] (.var 0) t :=
    (ExactLookup.variable_iff (d := []) (g := [target]) (i := 0) trivial rfl kp kt).mp
      (replace_from_closed (F1.Embedding.hasKind_embed kp) old use)
  have nx : BetaNormal X := .arr nu nu
  have ny : BetaNormal (.arr X U) := .arr nx nu
  have diff : ¬ Conv (output U) (output X) :=
    fun cv => (by decide : output U ≠ output X) (same_normal (.arr nx nx) (.arr ny ny) cv)
  have kx : F1.HasKind [] X .star := .arr ku ku
  have ky : F1.HasKind [] (.arr X U) .star := .arr kx ku
  exact ⟨source_identity, accepted, rfl, by decide, supplier, rfl, rfl, (request true).typing, (request false).typing,
    fun h => diff (arrow_lookup h), fun h => diff (arrow_lookup h).sym,
    exactUse (.arr kx kx) (request true).typing, exactUse (.arr ky ky) (request false).typing⟩

private abbrev idCtor := Ty.abs .star (.var 0)
private abbrev expandedId := Ty.abs .star (.app idCtor (.var 0))
private abbrev duplicate := Ty.all Rigid.high (.arr (observed idCtor) (observed expandedId))
private abbrev unmerged := Ty.all .star (.all .star (.arr (.var 0) (.var 1)))

private theorem kdup : HasKind [] duplicate .star := by
  exact .all (.arr (.app (.var rfl) (.abs (.var rfl)))
    (.app (.var rfl) (.abs (.app (.abs (.var rfl)) (.var rfl)))))

/-- Two syntactically different inputs β-normalize to the same constructor.
They get one slot. Giving them two independent slots would lose the supplier. -/
theorem duplicate_slots :
    idCtor ≠ expandedId ∧ Conv expandedId idCtor ∧ HasType [] [] Term.identity duplicate ∧
    candidate kdup = some U ∧ F1.HasType [] [] Term.identity U ∧
    ¬ F1.HasType [] [] Term.identity unmerged := by
  have equal : Conv expandedId idCtor := .abs .beta
  have dom := LocalTrace.left (LocalTrace.unAll kdup)
  have ran := LocalTrace.right (LocalTrace.unAll kdup)
  have prod : HasType [] [] Term.identity duplicate :=
    .gen (.lam dom (.conv (.var rfl dom) (.app .refl equal.sym) ran))
  have np : BetaNormal (observed idCtor) := .app .var (.abs .var) (by intro _ _ h; cases h)
  have accepted : candidate kdup = some U := by
    unfold candidate
    rw [LocalKinding.key_of_normal kdup (.all (.arr np np)) (.all (.arr .refl (.app .refl equal)))]
    decide
  refine ⟨by decide, equal, prod, accepted, F1.polymorphicIdentity, ?_⟩
  intro bad
  have opened := open_prefix (ks := [.star, .star]) (a := .arr (.var 0) (.var 1))
    (F1.Embedding.hasType_embed bad)
  have simple := NormalProducer.ordinary (by decide) (by simp [OrdinaryCtx])
    (by simp [ProperCtx]) opened (.arr .var .var)
  cases simple with
  | lam _ _ body =>
    cases body with
    | var look _ _ => cases look

end FrontierResearch.Lowering.OpenObservationExamples
