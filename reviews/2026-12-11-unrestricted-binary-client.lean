import FrontierResearch.Lowering.BinaryCross
import FrontierResearch.Lowering.BinaryLowering
import FrontierResearch.Lowering.FiniteProperPresentation

/-!
# Independent client audit for the unrestricted binary source

This file deliberately consumes the public `BinaryLowering.uniform` theorem
from a separate client.  It does not inspect the generated declaration or
reprove the canonical-cut construction.  It checks two things that a user of
the theorem needs to know:

* the inhabited high source from `BinaryCross` really supplies two exact,
  incomparable calls after the generic lowering theorem is applied; and
* `FiniteProperPresentation.build` accepts mixed function arities and the
  empty family, so its quantification is genuinely finite rather than
  silently assuming at least one function or point.

The first theorem reuses the previously checked concrete caller/source.  The
new work is the independent application of `BinaryLowering.uniform` and the
readback of both calls through its universal eliminator.
 -/
namespace FrontierResearch.Lowering.UnrestrictedBinaryClientAudit

open Problem5 Problem5.Omega
open BinaryCross BinaryLowering FiniteProperPresentation

abbrev auditU : Ty := Rigid.unitTy
abbrev auditV : Ty := .arr auditU auditU
abbrev auditW : Ty := .arr auditV auditV
abbrev auditX : Ty := .arr auditV auditW
abbrev auditHighId : Ty := .abs .star (.var 0)
abbrev auditHighU : Ty := .app (.var 0) auditHighId
abbrev auditHighV : Ty := .arr auditHighU auditHighU
abbrev auditHighW : Ty := .arr auditHighV auditHighV
abbrev auditHighX : Ty := .arr auditHighV auditHighW

def auditValues : Fin 14 → Ty
  | ⟨0, _⟩ => auditHighV
  | ⟨1, _⟩ => auditHighU
  | ⟨2, _⟩ => auditHighV
  | ⟨3, _⟩ => auditHighV
  | ⟨4, _⟩ => auditHighU
  | ⟨5, _⟩ => auditHighV
  | ⟨6, _⟩ => auditHighU
  | ⟨7, _⟩ => auditHighW
  | ⟨8, _⟩ => auditHighV
  | ⟨9, _⟩ => auditHighU
  | ⟨10, _⟩ => auditHighV
  | ⟨11, _⟩ => auditHighV
  | ⟨12, _⟩ => auditHighW
  | ⟨13, _⟩ => auditHighX

abbrev auditDemandA (t : Ty) : BinaryProbes.Pair := (.arr t t, t)
abbrev auditDemandB (t : Ty) : BinaryProbes.Pair := (.arr t t, .arr t t)
abbrev auditDemandC (t : Ty) : BinaryProbes.Pair := (t, .arr t t)
abbrev auditDemandD (t : Ty) : BinaryProbes.Pair :=
  (t, .arr (.arr t t) (.arr t t))

def auditDemand (t : Ty) : Ty :=
  BinaryProbes.source (auditDemandA t) (auditDemandB t)
    (auditDemandC t) (auditDemandD t)
    (auditDemandA t) (auditDemandB t)
    (.arr (.arr t t) (.arr t t))
    (.arr (.arr t t) (.arr (.arr t t) (.arr t t)))

private theorem auditU_kind : F1.HasKind [] auditU .star := by
  exact F1.Boundary.typing_is_proper F1.polymorphicIdentity

private theorem auditV_kind : F1.HasKind [] auditV .star := .arr auditU_kind auditU_kind

private theorem auditW_kind : F1.HasKind [] auditW .star := .arr auditV_kind auditV_kind

private theorem auditX_kind : F1.HasKind [] auditX .star := .arr auditV_kind auditW_kind

private theorem auditDemand_kind {t : Ty} (kt : F1.HasKind [] t .star) :
    F1.HasKind [] (auditDemand t) .star := by
  have v := F1.HasKind.arr kt kt
  have w := F1.HasKind.arr v v
  have x := F1.HasKind.arr v w
  exact BinaryProbes.source_first_kind
    v kt v v kt v kt w v kt v v w x

private theorem audit_source :
    HasType [] [] (F1.Q010.numeral 1)
      (OpenObservations.quantify [Rigid.high]
        (BinaryRepresentations.body auditValues)) := by
  exact BinaryCross.high_original

private theorem audit_calls :
    HasType [] [OpenObservations.quantify [Rigid.high]
      (BinaryRepresentations.body auditValues)] (.var 0) (auditDemand auditU) ∧
    HasType [] [OpenObservations.quantify [Rigid.high]
      (BinaryRepresentations.body auditValues)] (.var 0) (auditDemand auditV) ∧
    (¬ HasType [] [auditDemand auditU] (.var 0) (auditDemand auditV)) ∧
    (¬ HasType [] [auditDemand auditV] (.var 0) (auditDemand auditU)) := by
  exact BinaryCross.two_closed_callers

/-! The uniform theorem is exercised at the already inhabited high source.
The two caller proofs and both non-typability directions come from the
concrete source module; `allCalls` is the new generic lowering interface. -/
theorem uniform_replays_two_incomparable_calls :
    ∃ (p t u : Ty),
      F1.HasType [] [] (F1.Q010.numeral 1) p ∧
      F1.HasType [] [p] (.var 0) t ∧
      F1.HasType [] [p] (.var 0) u ∧
      ¬ HasType [] [t] (.var 0) u ∧
      ¬ HasType [] [u] (.var 0) t := by
  obtain ⟨p, hp, highLookup, allCalls⟩ :=
    BinaryLowering.uniform (v := auditValues) (outer := [Rigid.high]) audit_source
  have concrete := audit_calls
  have callU := concrete.1
  have callV := concrete.2.1
  have kindU : F1.HasKind [] _ .star := auditDemand_kind auditU_kind
  have kindV : F1.HasKind [] _ .star := auditDemand_kind auditV_kind
  have firstU := allCalls (d := []) (t := _) True.intro kindU callU
  have firstV := allCalls (d := []) (t := _) True.intro kindV callV
  exact ⟨p, _, _, hp, firstU, firstV,
    concrete.2.2.1, concrete.2.2.2⟩

/-! A mixed-arity finite presentation: one closed proper constant has arity
zero, while the crossed binary constructor has arity two. -/
abbrev mixedU : Ty := Rigid.unitTy
abbrev mixedG : Ty := BinaryCross.G

private theorem mixedU_kind : HasKind [] mixedU .star := by
  exact .all (.arr (.var rfl) (.var rfl))

private theorem mixedG_kind :
    HasKind [] mixedG (GenericInterfaceSelectors.arrows 2 .star) := by
  exact .abs (.abs (.arr (.var rfl) (.arr (.var rfl) (.var rfl))))

def mixedFunctions : Fin 2 → FunctionIn []
  | ⟨0, _⟩ => ⟨0, mixedU, mixedU_kind⟩
  | ⟨1, _⟩ => ⟨2, mixedG, mixedG_kind⟩

def mixedPoints : Fin 2 → Ty
  | ⟨0, _⟩ => mixedU
  | ⟨1, _⟩ => .arr mixedU mixedU

theorem mixedPoints_kind : ∀ i, HasKind [] (mixedPoints i) .star := by
  intro i
  have h : i = 0 ∨ i = 1 := by omega
  rcases h with rfl | rfl
  · exact mixedU_kind
  · exact .arr mixedU_kind mixedU_kind

theorem mixed_presentation_exists :
    Nonempty (Presentation mixedFunctions mixedPoints) := by
  exact ⟨FiniteProperPresentation.build mixedFunctions mixedPoints mixedPoints_kind⟩

def mixedPresentation : Presentation mixedFunctions mixedPoints :=
  FiniteProperPresentation.build mixedFunctions mixedPoints mixedPoints_kind

def mixedNullary : Call mixedFunctions 2 :=
  ⟨⟨0, by decide⟩, Fin.elim0⟩

def mixedBinary : Call mixedFunctions 2 :=
  ⟨⟨1, by decide⟩, fun i => i⟩

/-! The nullary output is checked against the stored first point through the
presentation's equality field.  This is a concrete use of `equalPoint`, not
just an existence check for the presentation. -/
theorem mixed_nullary_equal_first_point :
    (mixedPresentation.form mixedNullary.fn).bind
        (fun j => mixedPresentation.point (mixedNullary.args j)) =
      mixedPresentation.point 0 := by
  apply (mixedPresentation.equalPoint mixedNullary 0).mp
  change Conv mixedU mixedU
  exact Conv.refl

private theorem audit_beta_g (s t : Ty) :
    Conv (BinaryProbes.eval mixedG (s, t)) (.arr s (.arr t t)) := by
  apply Conv.trans (Conv.app Conv.beta Conv.refl)
  apply Conv.trans Conv.beta
  simp only [instantiate, Ty.subst, liftSub]
  have hsub : (fun | 0 => t | n+1 => .var n) = FiniteClients.oneSub t := by
    funext i
    cases i <;> rfl
  have hdrop : Ty.subst (fun | 0 => t | n+1 => .var n)
      (Ty.rename Nat.succ s) = s := by
    calc
      Ty.subst (fun | 0 => t | n+1 => .var n)
          (Ty.rename Nat.succ s) =
          Ty.subst (FiniteClients.oneSub t) (Ty.rename Nat.succ s) :=
        congrArg (fun sub => Ty.subst sub (Ty.rename Nat.succ s)) hsub
      _ = s := StateTransition.drop_rename s t
  apply Conv.arr
  · exact hdrop.symm ▸ Conv.refl
  · exact Conv.refl

/-! The binary call is a distinct, nonconstant call.  The presentation's
`equalCalls` field turns any hypothetical conversion into equality of the
two first-order call trees; the latter is false by direct computation. -/
theorem mixed_nullary_binary_not_convertible :
    ¬ Conv (mixedNullary.output mixedPoints)
      (mixedBinary.output mixedPoints) := by
  intro cv
  have cv' : Conv mixedU (BinaryProbes.eval mixedG (auditV, mixedU)) := by
    simpa [Call.output, mixedNullary, mixedBinary, mixedPoints, mixedFunctions,
      auditV, auditU, mixedU, mixedG,
      BinaryProbes.eval,
      GenericInterfaceSelectors.applyVector,
      GenericInterfaceSelectors.applyArgs] using cv
  have normalized : Conv mixedU (.arr auditV (.arr mixedU mixedU)) :=
    cv'.trans (audit_beta_g auditV mixedU)
  have same := ObserverPairs.same_normal
    ((ConversionKeys.isNormal_iff _).1 (by decide))
    ((ConversionKeys.isNormal_iff _).1 (by decide)) normalized
  exact (by decide : mixedU ≠ .arr auditV (.arr mixedU mixedU)) same

theorem mixed_equalCalls_rules_out_code_equality :
    ¬ ((mixedPresentation.form mixedNullary.fn).bind
          (fun j => mixedPresentation.point (mixedNullary.args j)) =
        (mixedPresentation.form mixedBinary.fn).bind
          (fun j => mixedPresentation.point (mixedBinary.args j))) := by
  intro eq
  exact mixed_nullary_binary_not_convertible
    ((mixedPresentation.equalCalls mixedNullary mixedBinary).mpr eq)

/-! The same builder accepts no functions and no points.  This is a scope
check for the quantifiers, not a claim that the empty presentation has useful
calls. -/
def emptyFunctions : Fin 0 → FunctionIn [] := Fin.elim0
def emptyPoints : Fin 0 → Ty := Fin.elim0

theorem empty_presentation_exists :
    Nonempty (Presentation emptyFunctions emptyPoints) := by
  exact ⟨FiniteProperPresentation.build emptyFunctions emptyPoints
    (fun i => i.elim0)⟩

end FrontierResearch.Lowering.UnrestrictedBinaryClientAudit
