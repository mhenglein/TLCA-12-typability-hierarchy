import FrontierResearch.Lowering.ReturnedFunction
import FrontierResearch.Lowering.NeutralSlotLowering
import FrontierResearch.Lowering.ExactLookup
import FrontierResearch.Lowering.SplitErasure

/-! A source-only joint replay criterion for two calls on a returned function.

The source body is checked with the two fixed first-order observations `I` and
`D`.  The checker supplies one declaration for the closed operand `P`, while
the two observations become the two ordinary variables generalized inside the
operator's lambda.  No target typing of the operator or operand is assumed. -/
namespace FrontierResearch.Lowering.JointReturned

open Problem5 Problem5.Omega OmegaTrace
open LocalReduction ConversionCore ConversionNormal
open ReturnedFunction

private abbrev high := Rigid.high

private def table : NeutralSlotLowering.Table 2 where
  value := ObservationSlots.twoInputs
  kind := ObservationSlots.twoInputs_omega_kind
  normal := ObservationSlots.twoInputs_normal
  distinct := ObservationSlots.twoInputs_pairwise

/-- Run the body checker on the fixed identity and duplication inputs. -/
def bodyOK (body : Trace [high] [P] b (endo hI hD)) :=
  SlotRecognition.traceOK (NeutralSlotLowering.reader table []) [] body

private def basis : SlotTrace.Basis := NeutralSlotLowering.basis table []

private theorem p_rep (P : Ty) (kp : F1.HasKind [] P .star) :
    SlotTrace.Represents basis [] P P .star := by
  refine ⟨?_, ?_⟩
  · simpa [basis, NeutralSlotLowering.basis, table] using
      (Shared.closed_kind (d := [.star, .star]) kp)
  · change Conv (P.subst (ObservationSlots.sub ObservationSlots.twoInputs 0)) P
    rw [Shared.closed_sub kp]
    exact .refl

private theorem target_kind :
    F1.HasKind [.star, .star] (endo (.var 0) (.var 1)) .star := by
  have a : F1.HasKind [.star, .star] (.var 0) .star := .var rfl
  have b : F1.HasKind [.star, .star] (.var 1) .star := .var rfl
  exact .arr (.arr a b) (.arr a b)

private theorem target_sub :
    (endo (.var 0) (.var 1)).subst (ObservationSlots.sub ObservationSlots.twoInputs 0) =
      endo hI hD := by
  change Ty.arr
      (Ty.arr (ObservationSlots.sub ObservationSlots.twoInputs 0 0)
        (ObservationSlots.sub ObservationSlots.twoInputs 0 1))
      (Ty.arr (ObservationSlots.sub ObservationSlots.twoInputs 0 0)
        (ObservationSlots.sub ObservationSlots.twoInputs 0 1)) = _
  rw [ObservationSlots.two_slot_zero, ObservationSlots.two_slot_one]
  rfl

private theorem replay_body
    (kp : F1.HasKind [] P .star)
    (body : Trace [high] [P] b (endo hI hD))
    (ok : bodyOK body = true) :
    F1.HasType [.star, .star] [P] b (endo (.var 0) (.var 1)) := by
  obtain ⟨t, rep, typed⟩ := SlotTrace.replay body
    ((SlotRecognition.traceOK_iff (NeutralSlotLowering.reader table []) [] body).mp ok)
    (.cons (p_rep P kp) .nil)
  have source : Conv
      ((endo (.var 0) (.var 1)).subst (ObservationSlots.sub ObservationSlots.twoInputs 0))
      (endo hI hD) := by
    rw [target_sub]
    exact .refl
  have compared : Conv (t.subst (ObservationSlots.sub ObservationSlots.twoInputs 0))
      ((endo (.var 0) (.var 1)).subst (ObservationSlots.sub ObservationSlots.twoInputs 0)) :=
    rep.compare.trans (.sym source)
  have cast : Conv t (endo (.var 0) (.var 1)) :=
    (basis.reflect [] rep.kind target_kind compared)
  have castF1 := ConversionReflection.reflect_conv (ha := rep.kind) (hb := target_kind) cast
  have castF1' : F1.Conv [.star, .star] .star t (endo (.var 0) (.var 1)) := by
    simpa [basis, NeutralSlotLowering.basis, table] using castF1
  have typed' : F1.HasType [.star, .star] [P] b t := by
    simpa [basis, NeutralSlotLowering.basis, table] using typed
  exact F1.HasType.conv (d := [.star, .star]) (g := [P]) (m := b)
    (a := t) (b := endo (.var 0) (.var 1)) typed' castF1' target_kind

/-- A passing source body gets one shared F₁ declaration.  The two ordinary
observations become the two quantified variables; the term variable `x` keeps
the arbitrary closed first-order declaration `P`. -/
theorem lower_operator
    (kp : F1.HasKind [] P .star)
    (body : Trace [high] [P] b (endo hI hD))
    (ok : bodyOK body = true) :
    F1.HasType [] [] (.lam b) (.arr P declaration) := by
  have bodyTyped := replay_body kp body ok
  have closed : P.rename Nat.succ = P :=
    ObservationSlots.closed_rename (F1.Embedding.hasKind_embed kp)
  have shifted : F1.HasType [.star, .star] [P.rename Nat.succ] b
      (endo (.var 0) (.var 1)) := by
    simpa [closed] using bodyTyped
  have first : F1.HasType [.star] [P] b
      (.all .star (endo (.var 0) (.var 1))) :=
    .gen shifted
  have shiftedFirst : F1.HasType [.star] [P.rename Nat.succ] b
      (.all .star (endo (.var 0) (.var 1))) := by
    simpa [closed] using first
  have second : F1.HasType [] [P] b declaration := by
    change F1.HasType [] [P] b (.all .star (.all .star (endo (.var 0) (.var 1))))
    exact .gen shiftedFirst
  exact .lam kp second

private abbrev fx := Term.app (.var 2) (.var 1)
private abbrev clientEnv (P : Ty) := [kType, P, Ty.arr P source]
private abbrev clientLowEnv (P : Ty) := [kType, P, Ty.arr P declaration]

private theorem u_kind (d : List Kind) : F1.HasKind d U .star :=
  .all (.arr (.var rfl) (.var rfl))

private def source_use (P : Ty) (i : Bool) (kp : F1.HasKind [] P .star) :
    Trace [] (clientEnv P) fx (request i) := by
  have kP : HasKind [] P .star := F1.Embedding.hasKind_embed kp
  have kf : HasKind [] (Ty.arr P source) .star :=
    .arr kP (ReturnedFunction.source_kind (d := []))
  have base : Trace [] (clientEnv P) fx source :=
    .app (.var (i := 2) rfl kf) (.var (i := 1) rfl kP)
  apply Trace.conv (.inst base (ReturnedFunction.high_kind (d := []) i)) _
    (F1.Embedding.hasKind_embed (ReturnedFunction.request_kind (d := []) i))
  cases i <;> exact ConversionKeys.passes_conv 4 _

private def source_client (P : Ty) (kp : F1.HasKind [] P .star) :
    Trace [] [] client (Ty.arr (Ty.arr P source) (Ty.arr P result)) := by
  have kP : HasKind [] P .star := F1.Embedding.hasKind_embed kp
  have kf : HasKind [] (Ty.arr P source) .star :=
    .arr kP (ReturnedFunction.source_kind (d := []))
  have kk : HasKind [] kType .star :=
    F1.Embedding.hasKind_embed (ReturnedFunction.kType_kind (d := []))
  have body : Trace [] (clientEnv P) (.app (.app (.var 0) fx) fx) U :=
    .app (.app (.var (i := 0) rfl kk) (source_use P false kp)) (source_use P true kp)
  exact .lam kf (.lam kP (.lam kk body))

theorem source_choices_at (P : Ty) (kp : F1.HasKind [] P .star) :
    ComputedInstanceControls.highArguments (source_client P kp) =
      [ReturnedFunction.high false, ReturnedFunction.high true] := by
  rfl

theorem source_choices :
    ComputedInstanceControls.highArguments (source_client U (u_kind [])) =
      [ReturnedFunction.high false, ReturnedFunction.high true] :=
  source_choices_at U (u_kind [])

private def operator_source
    (kp : F1.HasKind [] P .star)
    (body : Trace [high] [P] b (endo hI hD)) :
    Trace [] [] (.lam b) (Ty.arr P source) := by
  have closed : P.rename Nat.succ = P :=
    ObservationSlots.closed_rename (F1.Embedding.hasKind_embed kp)
  have shifted : Trace [high] [P.rename Nat.succ] b (endo hI hD) := by
    simpa [closed] using body
  exact .lam (F1.Embedding.hasKind_embed kp) (.gen shifted)

/-- The original unreduced program has one source proof containing both
distinct higher-order choices.  Only the operator body trace and the operand
trace are inputs; no target term typing is used here. -/
def source_trace
    (kp : F1.HasKind [] P .star)
    (body : Trace [high] [P] b (endo hI hD))
    (w : Term) (operand : Trace [] [] w P) :
    Trace [] [] (programAt b w) result := by
  exact .app (.app (source_client P kp) (operator_source kp body)) operand

private theorem low_use (P : Ty) (i : Bool) (kp : F1.HasKind [] P .star) :
    F1.HasType [] (clientLowEnv P) fx (request i) := by
  have kP : F1.HasKind [] P .star := kp
  have kf : F1.HasKind [] (Ty.arr P declaration) .star :=
    .arr kP (ReturnedFunction.declaration_kind (d := []))
  have base : F1.HasType [] (clientLowEnv P) fx declaration :=
    .app (.var (i := 2) rfl kf) (.var (i := 1) rfl kP)
  have first := F1.HasType.inst base (ReturnedFunction.out_kind (d := []) i)
  have second := F1.HasType.inst first (u_kind [])
  cases i <;> exact second

private theorem low_client (P : Ty) (kp : F1.HasKind [] P .star) :
    F1.HasType [] [] client (Ty.arr (Ty.arr P declaration) (Ty.arr P result)) := by
  have kP := kp
  have kf : F1.HasKind [] (Ty.arr P declaration) .star :=
    .arr kP (ReturnedFunction.declaration_kind (d := []))
  have kk : F1.HasKind [] kType .star :=
    ReturnedFunction.kType_kind (d := [])
  have body : F1.HasType [] (clientLowEnv P)
      (.app (.app (.var 0) fx) fx) U :=
    .app (.app (.var (i := 0) rfl kk) (low_use P false kp)) (low_use P true kp)
  exact .lam kf (.lam kP (.lam kk body))

/-- Source traces alone imply an F₁ typing of the identical unreduced term.
The operand is lowered by the exact ordinary-lookup theorem at its given
first-order type. -/
theorem lower_program
    (kp : F1.HasKind [] P .star)
    (body : Trace [high] [P] b (endo hI hD))
    (body_ok : bodyOK body = true)
    (w : Term) (operand : Trace [] [] w P)
    (operand_ok : firstOnly operand = true) :
    F1.HasType [] [] (programAt b w) result := by
  have op := lower_operator kp body body_ok
  have ordinary : ExactLookup.Ordinary [] [] w P := ⟨operand, operand_ok⟩
  have wf : SubjectPreservation.WellFormed [] [] := by
    intro t h
    simp at h
  have wLow : F1.HasType [] [] w P :=
    ExactLookup.Ordinary.exact_typing ordinary trivial wf kp
  exact .app (.app (low_client P kp) op) wLow

/-- At the polymorphic identity input, raw syntax can discharge the operand
even when its source trace uses higher-order instantiations. -/
theorem lower_split_program (body : Trace [high] [U] b (endo hI hD)) (ok : bodyOK body = true)
    (operand : HasType [] [] w U) (live : SingleRedex.redexes (SplitErasure.split w).subject = 0)
    (rest : SplitErasure.normalDiscarded w = true) : F1.HasType [] [] (programAt b w) result :=
  .app (.app (low_client U (u_kind [])) (lower_operator (u_kind []) body ok))
    (SplitErasure.identity operand live rest)

/-! ## A nontrivial control and an erasing operand -/

def repeatedBody : Term :=
  .lam (.lam (.app (.var 2) (.app (.var 2) (.app (.var 1) (.var 0)))))

def repeatedOperator : Term := .lam repeatedBody

private def repeated_body_trace :
    Trace [high] [U] repeatedBody (endo hI hD) := by
  have ku : HasKind [high] U .star :=
    F1.Embedding.hasKind_embed (u_kind [high])
  have ki : HasKind [high] I Rigid.unary :=
    .abs (.var rfl)
  have kd : HasKind [high] D Rigid.unary :=
    .abs (.arr (.var rfl) (.var rfl))
  have khi : HasKind [high] hI .star := .app (.var rfl) ki
  have khd : HasKind [high] hD .star := .app (.var rfl) kd
  have kh : HasKind [high] (Ty.arr hI hD) .star := .arr khi khd
  have x : Trace [high] [hI, Ty.arr hI hD, U] (.var 2) U := .var rfl ku
  have xAt : Trace [high] [hI, Ty.arr hI hD, U] (.var 2) (Ty.arr hD hD) :=
    .inst x khd
  have h : Trace [high] [hI, Ty.arr hI hD, U] (.var 1) (Ty.arr hI hD) :=
    .var rfl kh
  have y : Trace [high] [hI, Ty.arr hI hD, U] (.var 0) hI := .var rfl khi
  have hy : Trace [high] [hI, Ty.arr hI hD, U]
      (.app (.var 1) (.var 0)) hD := .app h y
  have once : Trace [high] [hI, Ty.arr hI hD, U]
      (.app (.var 2) (.app (.var 1) (.var 0))) hD := .app xAt hy
  have twice : Trace [high] [hI, Ty.arr hI hD, U]
      (.app (.var 2) (.app (.var 2) (.app (.var 1) (.var 0)))) hD :=
    .app xAt once
  exact .lam kh (.lam khi twice)

theorem repeated_body_passes :
    bodyOK repeated_body_trace = true := by
  apply (SlotRecognition.traceOK_iff ..).mpr
  have left : SlotTrace.Represents basis [] (.var 0) hI .star := by
    refine ⟨.var rfl, ?_⟩
    change Conv (ObservationSlots.sub ObservationSlots.twoInputs 0 0) hI
    rw [ObservationSlots.two_slot_zero]
    exact .refl
  have right : SlotTrace.Represents basis [] (.var 1) hD .star := by
    refine ⟨.var rfl, ?_⟩
    change Conv (ObservationSlots.sub ObservationSlots.twoInputs 0 1) hD
    rw [ObservationSlots.two_slot_one]
    exact .refl
  have domain : SlotTrace.Fits basis [] (.arr hI hD) .star :=
    ⟨_, .arr left.kind right.kind, .arr left.compare right.compare⟩
  have observed : SlotTrace.Fits basis [] hD .star := ⟨_, right⟩
  have bound : SlotTrace.Fits basis [.star] (.arr (.var 0) (.var 0)) .star :=
    ⟨.arr (.var 0) (.var 0), .arr (.var rfl) (.var rfl), .refl⟩
  exact ⟨domain, ⟨_,left⟩, observed, ⟨bound,observed,trivial⟩,
    observed, ⟨bound,observed,trivial⟩, observed, trivial, trivial⟩

theorem repeated_operator_lowered :
    F1.HasType [] [] repeatedOperator (Ty.arr U declaration) :=
  lower_operator (P := U) (b := repeatedBody) (u_kind []) repeated_body_trace
    repeated_body_passes

def discardedOperand : Term := ForwardingBoundary.discard Term.identity

theorem discarded_operand_is_nonnormal :
    SingleRedex.redexes discardedOperand ≠ 0 := by
  decide

theorem discarded_operand_split_conditions :
    SingleRedex.redexes (SplitErasure.split discardedOperand).subject = 0 ∧
      SplitErasure.normalDiscarded discardedOperand = true := by
  have atI : SplitErasure.split Term.identity = ⟨Term.identity, []⟩ := by
    rw [SplitErasure.split_step]; rfl
  have atW : SplitErasure.split discardedOperand = ⟨Term.identity, [Term.identity]⟩ := by
    rw [SplitErasure.split_step]
    change (⟨(SplitErasure.split Term.identity).subject, (SplitErasure.split Term.identity).discarded ++
      (SplitErasure.split Term.identity).subject :: (SplitErasure.split Term.identity).discarded⟩ : SplitErasure.Parts) = _
    rw [atI]; rfl
  unfold SplitErasure.normalDiscarded
  rw [atW]
  decide

private def operandTrace : Trace [] [] discardedOperand U := by
  have k : HasKind [.star] (.var 0) .star := .var rfl
  have id : Trace [.star] [.var 0] Term.identity (Ty.arr (.var 0) (.var 0)) := .lam k (.var rfl k)
  exact .gen (.lam k (.app (.lam (.arr k k) (.var (i := 1) rfl k)) id))

theorem discarded_operand_trace :
    ∃ tr : Trace [] [] discardedOperand U, firstOnly tr = true := ⟨operandTrace,rfl⟩

/-- The concrete source derivation, available for independent replay. -/
def repeatedSource : Trace [] [] (programAt repeatedBody discardedOperand) result :=
  source_trace (u_kind []) repeated_body_trace _ operandTrace

/-- The complete trace of the repeated operator and the nonnormal operand
contains exactly the two higher-order constructor choices made by the client. -/
theorem repeated_choices :
    ComputedInstanceControls.highArguments repeatedSource =
      [ReturnedFunction.high false, ReturnedFunction.high true] := rfl

theorem discarded_operand_lowered :
    F1.HasType [] [] discardedOperand U := by
  obtain ⟨tr, ok⟩ := discarded_operand_trace
  exact ExactLookup.Ordinary.exact_typing ⟨tr, ok⟩ trivial
    (by intro t h; simp at h) (u_kind [])

theorem discarded_operand_split_identity :
    F1.HasType [] [] discardedOperand U := by
  apply SplitErasure.identity
    operandTrace.typing
  · exact discarded_operand_split_conditions.1
  · exact discarded_operand_split_conditions.2

theorem repeated_program_lowered :
    F1.HasType [] [] (programAt repeatedBody discardedOperand) result := by
  obtain ⟨operand, operand_ok⟩ := discarded_operand_trace
  exact lower_program (P := U) (b := repeatedBody) (u_kind []) repeated_body_trace
    repeated_body_passes discardedOperand operand operand_ok

theorem repeated_program_source_typed :
    HasType [] [] (programAt repeatedBody discardedOperand) result := by
  exact repeatedSource.typing

end FrontierResearch.Lowering.JointReturned
