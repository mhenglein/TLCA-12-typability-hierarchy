import FrontierResearch.Lowering.BinaryPrograms

/-! Check a real binary source with no requests, a live free type and term
variable, a nontrivial expansion, and a client that falls outside coverage. -/
namespace FrontierResearch.Lowering.UniformProgramsClient
open Problem5 Problem5.Omega IdentityClientTraces

abbrev E := F1.Q010.numeral 1
abbrev expanded := Term.app Term.identity E
abbrev unusedProgram := Term.app (.lam (.var 1)) expanded

private abbrev observed : Ty := .app (.var 0) (.abs .star (.var 0))
private abbrev row (_ : Fin 14) := observed

private theorem source :
    HasType [] [] E (OpenObservations.quantify [Rigid.high] (BinaryRepresentations.body row)) := by
  apply HasType.gen
  have k : HasKind [Rigid.high] observed .star := .app (.var rfl) (.abs (.var rfl))
  apply (BinaryProbes.source_iff (BinaryProbes.source_kind k k k k k k k k k k k k k k)).mpr
  let pr := Ty.abs .star (.abs .star (.var 0))
  have kp : HasKind [Rigid.high] pr BinaryProbes.binary := .abs (.abs (.var rfl))
  have selected : Conv (.app (.app pr observed) observed) observed :=
    (Conv.app .beta .refl).trans .beta
  exact ⟨pr,pr,kp,kp,.refl,.refl,selected,selected⟩

private theorem path : LinearExpansion.LinearSteps expanded E :=
  .cons (.beta (.var 0) _ (by decide)) (.refl _)

private def unused (s : Ty) :
    OmegaTrace.Trace [.star] [s,.var 0] (.var 1) (.var 0) :=
  .var rfl (.var rfl)

private theorem zero_uses (s : Ty) : Covered 0 (unused s) [] :=
  .var rfl _ (by decide) (.var rfl)

/-- The client's result is its free x : X. Its local supplier is (λz.z) E.
The same p types E and this unreduced supplier, with zero uses in the client. -/
theorem unused_in_open_context :
    ∃ p, F1.HasType [] [] E p ∧ F1.HasType [] [] expanded p ∧
      F1.HasType [.star] [p,.var 0] (.var 1) (.var 0) ∧
      HasType [.star] [.var 0] unusedProgram (.var 0) ∧
      F1.HasType [.star] [.var 0] unusedProgram (.var 0) := by
  obtain ⟨p,typed,_,every⟩ := BinaryPrograms.uniform_programs (row := row) (outer := [Rigid.high]) source
  obtain ⟨expansion,clients⟩ := every path
  exact ⟨p,typed,expansion,clients (unused _) (zero_uses _) ⟨inferInstance,trivial⟩⟩

private abbrev highDomain : Ty := .all Rigid.high Rigid.unitTy

private theorem high_kind : HasKind [] highDomain .star :=
  .all (.all (.arr (.var rfl) (.var rfl)))

private theorem outside : ¬ F1.HasKind d highDomain .star := by
  intro h
  cases h
  exact F1.not_firstKind_order_two inferInstance

private def highLambda (s : Ty) :
    OmegaTrace.Trace [] [s] Term.identity (.arr highDomain highDomain) :=
  .lam high_kind (.var rfl high_kind)

private theorem result_kind {v : OmegaTrace.Trace d g m t} (h : Covered i v rs) :
    F1.HasKind d t .star := by
  induction h with
  | use _ k => exact k
  | var _ _ _ k => exact k
  | lam _ k _ ih => exact .arr k ih
  | app _ _ op _ => cases op with | arr _ b => exact b
  | gen _ ih => exact .all ih
  | inst _ ka _ ih => cases ih with | all kb => exact F1.Boundary.kind_instantiate kb ka
  | conv _ _ kt _ _ => exact kt

/-- This client has an actual Fω derivation. Its unmarked lambda domain is
higher order, so this trace is outside the theorem for *every* request list. -/
example (s : Ty) (rs : List Ty) : ¬ Covered 0 (highLambda s) rs := by
  intro h
  cases result_kind h with
  | arr k _ => exact outside k

private def unusedHigh (s : Ty) :
    OmegaTrace.Trace [.star] [s,.var 0,highDomain] (.var 1) (.var 0) :=
  .var rfl (.var rfl)

/-- The actual source context contains the used x:X and one unused higher-order
declaration. The first-order witness has a well-formed context and still gives
the unreduced open term the original free result X. -/
theorem open_result_in_well_formed_context :
    (∀ a ∈ ([.var 0,highDomain] : List Ty), HasKind [.star] a .star) ∧
    (¬ ∀ a ∈ ([.var 0,highDomain] : List Ty), F1.HasKind [.star] a .star) ∧
    ∃ g, (∀ a ∈ g, F1.HasKind [.star] a .star) ∧
      F1.HasType [.star] g unusedProgram (.var 0) := by
  have ctx : F1.FirstContext [.star] := ⟨inferInstance,trivial⟩
  refine ⟨?_,fun h => outside (h highDomain (by simp)),?_⟩
  · intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · exact .var rfl
    · exact ProducersSyntax.omega_closed high_kind
  · apply BinaryPrograms.well_formed_program (row := row) (outer := [Rigid.high])
      source path (unusedHigh _) (requests := []) _ ctx
    exact Covered.var rfl _ (by decide) (.var rfl)

example : F1.Typable unusedProgram := by
  obtain ⟨g, valid, typing⟩ := open_result_in_well_formed_context.2.2
  exact ⟨[.star],g,.var 0,⟨inferInstance,trivial⟩,valid,typing⟩

end FrontierResearch.Lowering.UniformProgramsClient
