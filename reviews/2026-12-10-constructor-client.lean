import FrontierResearch.Lowering.ConstructorProgram
import FrontierResearch.Lowering.ConstantConstructorJoin
import FrontierResearch.Lowering.ConstructorBoundary
import FrontierResearch.Lowering.ConstructorFamily

namespace ExternalIntegratedAudit

open FrontierResearch
open FrontierResearch.Problem5
open FrontierResearch.Problem5.Omega
open FrontierResearch.Lowering

open ConstructorExamples

private theorem unit_first : F1.HasKind [] ConstructorExamples.U .star := by
  exact .all (.arr (.var rfl) (.var rfl))

private theorem unit_omega : HasKind [] ConstructorExamples.U .star := by
  exact .all (.arr (.var rfl) (.var rfl))

private theorem v_first : F1.HasKind [] ConstructorExamples.V .star :=
  .arr unit_first unit_first

private theorem w_first : F1.HasKind [] ConstructorExamples.W .star :=
  .arr v_first v_first

private theorem v_omega : HasKind [] ConstructorExamples.V .star :=
  .arr unit_omega unit_omega

private theorem w_omega : HasKind [] ConstructorExamples.W .star :=
  .arr v_omega v_omega

/- The actual closed source and caller are used as premises. -/
example : HasType [] [] (F1.Q010.numeral 1) ConstructorExamples.scheme :=
  ConstructorExamples.source

example : HasType [] [ConstructorExamples.scheme] (.var 0)
    (ConstructorExamples.demand ConstructorExamples.U) :=
  ConstructorExamples.caller unit_first

/- Replaying the finite Serves statement at one exact, inhabited request. -/
example : ∃ p, F1.HasType [] [] (F1.Q010.numeral 1) p ∧
    F1.HasType [] [p] (.var 0) (ConstructorExamples.demand ConstructorExamples.U) := by
  have family : FiniteSharing.Serves (F1.Q010.numeral 1) ConstructorExamples.scheme :=
    FiniteConstructor.of_arrow_source
      (outer := [Rigid.high]) (ks := [Rigid.unary]) ConstructorExamples.source
  obtain ⟨p, hp, calls⟩ := family (n := 1)
    (fun _ : Fin 1 => ConstructorExamples.demand ConstructorExamples.U)
    (fun _ => ConstructorExamples.demand_kind unit_first)
    (fun _ => ConstructorExamples.caller unit_first)
  exact ⟨p, hp, calls (0 : Fin 1)⟩

/- Replaying the open-family statement with one empty first-order caller
   context and the same inhabited demand. -/
example : ∃ p, F1.HasType [] [] (F1.Q010.numeral 1) p ∧
    F1.HasType [] [p] (.var 0) (ConstructorExamples.demand ConstructorExamples.U) := by
  obtain ⟨values, args, shape⟩ :=
    ConstructorSource.factor (outer := [Rigid.high]) (ks := [Rigid.unary])
      ConstructorExamples.source
  obtain ⟨p, hp, calls⟩ := FiniteConstructor.open_family
    (outer := [Rigid.high]) (ks := [Rigid.unary])
    (ka := LocalKinding.proper ConstructorExamples.source) shape args
    (ds := fun _ : Fin 1 => []) (ctx := fun _ => trivial)
    (t := fun _ : Fin 1 => ConstructorExamples.demand ConstructorExamples.U)
    (kt := fun _ => ConstructorExamples.demand_kind unit_first)
    (use := fun _ => ConstructorExamples.caller unit_first)
  exact ⟨p, hp, calls (0 : Fin 1)⟩

/- Exercise source-row extraction directly.  No guessed constructor list is
   supplied; factor and from_lookup recover it from source and caller. -/
example : True := by
  obtain ⟨values, args, shape⟩ :=
    ConstructorSource.factor (outer := [Rigid.high]) (ks := [Rigid.unary])
      ConstructorExamples.source
  obtain ⟨ctx, row⟩ := ConstructorRows.from_lookup
    (LocalKinding.proper ConstructorExamples.source) shape args
    (ConstructorExamples.caller unit_first)
    (ConstructorExamples.demand_kind unit_first)
  exact trivial

/- Replay the complete finite and whole-program statements, including the
   same p across the supplier, client body and unreduced application. -/
example : FiniteSharing.Serves (F1.Q010.numeral 1) ConstructorExamples.scheme :=
  ConstructorProgram.family

example : ∃ p, F1.HasType [] []
      (.app Term.identity (F1.Q010.numeral 1)) p ∧
    F1.HasType [] [p] IdentityClientTraces.twoUseBody
      (Ty.arr (Ty.arr (ConstructorExamples.demand ConstructorExamples.U)
        (Ty.arr (ConstructorExamples.demand ConstructorExamples.V)
          ConstructorExamples.V)) ConstructorExamples.V) ∧
    F1.HasType [] []
      (.app (.lam IdentityClientTraces.twoUseBody)
        (.app Term.identity (F1.Q010.numeral 1)))
      (Ty.arr (Ty.arr (ConstructorExamples.demand ConstructorExamples.U)
        (Ty.arr (ConstructorExamples.demand ConstructorExamples.V)
          ConstructorExamples.V)) ConstructorExamples.V) := by
  exact ConstructorProgram.whole_program

/- Independently quantified operands are checked at arbitrary inhabited
   probes, and their raw application is checked at T -> T. -/
example : True := by
  have h := ConstantConstructorJoin.uniform
    (outer := []) (a := ConstructorExamples.U) (b := ConstructorExamples.V)
    (c := ConstructorExamples.W) (j := ConstructorExamples.U)
    (e := ConstructorExamples.V) (f := ConstructorExamples.W)
    (t := ConstructorExamples.U)
    unit_omega v_omega w_omega unit_omega v_omega w_omega unit_omega
  obtain ⟨source, lookup⟩ := h
  exact trivial

example : True := by
  obtain ⟨operator, operand, applied⟩ := ConstantConstructorJoin.applied_identities
    (a := ConstructorExamples.U) (b := ConstructorExamples.V)
    (c := ConstructorExamples.W) (t := ConstructorExamples.U)
    unit_first v_first w_first unit_first
  have _ := operator
  have _ := operand
  have _ := applied
  exact trivial

end ExternalIntegratedAudit
