import FrontierResearch.Lowering.JointReturned

namespace IndependentQ113

open FrontierResearch
open FrontierResearch.Problem5
open FrontierResearch.Problem5.Omega
open FrontierResearch.Lowering
open FrontierResearch.Lowering.OmegaTrace
open FrontierResearch.Lowering.LocalReduction
open FrontierResearch.Lowering.ReturnedFunction
open FrontierResearch.Lowering.JointReturned

abbrev U := ReturnedFunction.U
abbrev I := ReturnedFunction.I
abbrev D := ReturnedFunction.D
abbrev hI := ReturnedFunction.hI
abbrev hD := ReturnedFunction.hD
private theorem uKind (d : List Kind) : F1.HasKind d U .star :=
  .all (.arr (.var rfl) (.var rfl))

private def myTable : NeutralSlotLowering.Table 2 where
  value := ObservationSlots.twoInputs
  kind := ObservationSlots.twoInputs_omega_kind
  normal := ObservationSlots.twoInputs_normal
  distinct := ObservationSlots.twoInputs_pairwise

private def myBasis : SlotTrace.Basis := NeutralSlotLowering.basis myTable []

def nestedBody : Term :=
  .lam (.lam (.app (.var 2)
    (.app (.var 1) (.app (.var 2) (.var 0)))))

def nestedBodyTrace : Trace [Rigid.high] [U] nestedBody (endo hI hD) := by
  have ku : HasKind [Rigid.high] U .star :=
    F1.Embedding.hasKind_embed (uKind [Rigid.high])
  have ki : HasKind [Rigid.high] I Rigid.unary :=
    .abs (.var rfl)
  have kd : HasKind [Rigid.high] D Rigid.unary :=
    .abs (.arr (.var rfl) (.var rfl))
  have khi : HasKind [Rigid.high] hI .star := .app (.var rfl) ki
  have khd : HasKind [Rigid.high] hD .star := .app (.var rfl) kd
  have kh : HasKind [Rigid.high] (Ty.arr hI hD) .star := .arr khi khd
  have x : Trace [Rigid.high] [hI, Ty.arr hI hD, U] (.var 2) U := .var rfl ku
  have xAtI : Trace [Rigid.high] [hI, Ty.arr hI hD, U]
      (.var 2) (Ty.arr hI hI) := .inst x khi
  have y : Trace [Rigid.high] [hI, Ty.arr hI hD, U] (.var 0) hI := .var rfl khi
  have xy : Trace [Rigid.high] [hI, Ty.arr hI hD, U]
      (.app (.var 2) (.var 0)) hI := .app xAtI y
  have h : Trace [Rigid.high] [hI, Ty.arr hI hD, U]
      (.var 1) (Ty.arr hI hD) := .var rfl kh
  have hxy : Trace [Rigid.high] [hI, Ty.arr hI hD, U]
      (.app (.var 1) (.app (.var 2) (.var 0))) hD := .app h xy
  have xAtD : Trace [Rigid.high] [hI, Ty.arr hI hD, U]
      (.var 2) (Ty.arr hD hD) := .inst x khd
  have outer : Trace [Rigid.high] [hI, Ty.arr hI hD, U]
      (.app (.var 2) (.app (.var 1) (.app (.var 2) (.var 0)))) hD :=
    .app xAtD hxy
  exact .lam kh (.lam khi outer)

theorem nested_body_ok : bodyOK nestedBodyTrace = true := by
  change SlotRecognition.traceOK (NeutralSlotLowering.reader myTable []) [] nestedBodyTrace = true
  apply (SlotRecognition.traceOK_iff ..).mpr
  have left : SlotTrace.Represents myBasis [] (.var 0) hI .star := by
    refine ⟨.var rfl, ?_⟩
    change Conv (ObservationSlots.sub ObservationSlots.twoInputs 0 0) hI
    rw [ObservationSlots.two_slot_zero]
    exact .refl
  have right : SlotTrace.Represents myBasis [] (.var 1) hD .star := by
    refine ⟨.var rfl, ?_⟩
    change Conv (ObservationSlots.sub ObservationSlots.twoInputs 0 1) hD
    rw [ObservationSlots.two_slot_one]
    exact .refl
  have domain : SlotTrace.Fits myBasis [] (.arr hI hD) .star :=
    ⟨_, .arr left.kind right.kind, .arr left.compare right.compare⟩
  have observed : SlotTrace.Fits myBasis [] hD .star := ⟨_, right⟩
  have bound : SlotTrace.Fits myBasis [.star] (.arr (.var 0) (.var 0)) .star :=
    ⟨.arr (.var 0) (.var 0), .arr (.var rfl) (.var rfl), .refl⟩
  exact ⟨domain,
    ⟨⟨_, left⟩,
      ⟨observed,
        ⟨⟨bound, observed, trivial⟩,
          ⟨observed, trivial,
            ⟨⟨_, left⟩, ⟨bound, ⟨_, left⟩, trivial⟩, trivial⟩⟩⟩⟩⟩⟩

def nestedOperand : Term := Term.app Term.identity Term.identity

def nestedOperandTrace : Trace [] [] nestedOperand U := by
  have k : HasKind [.star] (.var 0) .star := .var rfl
  have identity : Trace [] [] Term.identity U := .gen (.lam k (.var rfl k))
  exact .app (.inst identity (F1.Embedding.hasKind_embed (uKind []))) identity

theorem nested_operand_first : firstOnly nestedOperandTrace = true := by rfl

/-- Choosing an ordinary trace for an arbitrary closed operand at P
is exactly as strong as an F₁ typing at P. -/
theorem ordinary_operand_iff (kp : F1.HasKind [] P .star) :
    (∃ tr : Trace [] [] w P, firstOnly tr = true) ↔ F1.HasType [] [] w P := by
  constructor
  · intro tr
    exact ExactLookup.Ordinary.exact_typing tr trivial (by intro t ht; cases ht) kp
  · exact LocalReduction.embed

theorem nested_program_lowered :
    F1.HasType [] [] (programAt nestedBody nestedOperand) result := by
  exact lower_program (P := U) (b := nestedBody) (uKind []) nestedBodyTrace nested_body_ok
    nestedOperand nestedOperandTrace nested_operand_first

theorem nested_program_source :
    HasType [] [] (programAt nestedBody nestedOperand) result := by
  exact (source_trace (P := U) (b := nestedBody) (uKind [])
    nestedBodyTrace nestedOperand nestedOperandTrace).typing

private theorem nested_closed_split :
    SplitErasure.split (ForwardingBoundary.discard Term.identity) =
      ⟨Term.identity, [Term.identity]⟩ := by
  rw [SplitErasure.split_step]
  change (⟨(SplitErasure.split Term.identity).subject,
    (SplitErasure.split Term.identity).discarded ++
      (SplitErasure.split Term.identity).subject ::
      (SplitErasure.split Term.identity).discarded⟩ : SplitErasure.Parts) = _
  rw [show SplitErasure.split Term.identity = ⟨Term.identity, []⟩ by
    rw [SplitErasure.split_step]; rfl]
  rfl

theorem nested_program_lowered_from_source_split :
    F1.HasType [] [] (programAt nestedBody (ForwardingBoundary.discard Term.identity)) result := by
  apply lower_split_program nestedBodyTrace nested_body_ok
    (ForwardingBoundary.discard_source
      Omega.polymorphicIdentity)
  · simpa [ForwardingBoundary.discard] using
      (show SingleRedex.redexes
          (SplitErasure.split (ForwardingBoundary.discard Term.identity)).subject = 0 by
        rw [nested_closed_split]
        rfl)
  · unfold SplitErasure.normalDiscarded
    rw [show SplitErasure.split (ForwardingBoundary.discard Term.identity) =
      ⟨Term.identity, [Term.identity]⟩ by exact nested_closed_split]
    decide

theorem revised_public_replay :
    HasType [] [] (programAt repeatedBody discardedOperand) result ∧
      (ComputedInstanceControls.highArguments repeatedSource =
        [ReturnedFunction.high false, ReturnedFunction.high true]) :=
  ⟨repeatedSource.typing, repeated_choices⟩

theorem existing_trace_controls :
    ComputedInstanceControls.highArguments ReturnedFunction.clientTrace =
        [ReturnedFunction.high false, ReturnedFunction.high true] ∧
      ¬ Conv (ReturnedFunction.request false) (ReturnedFunction.request true) := by
  have sc := ReturnedFunction.source_choices
  exact ⟨sc.1, sc.2⟩

end IndependentQ113
