import FrontierResearch.Lowering.ReturnedFunction

/-!
Independent review of issue #113 at commit
`fdcc9a7b20407515c9768205fde2d1bcd3c56a24`.

The positive client is read back from raw syntax, then checked with one F₁
declaration for each supplier.  The final controls separate the erasing
payload equivalence from the non-erasing returned-function question.
-/

namespace FrontierResearch.Lowering.ReviewReturned

open Problem5 Problem5.Omega
open ReturnedFunction

private abbrev U : Ty := Rigid.unitTy
private abbrev loop : Term := Term.app Term.selfApp Term.selfApp

/- The two supplier declarations are fixed before either high call is chosen:
   f is `v : U -> source/declaration`, while x is an independent U witness. -/
theorem one_declaration_each :
    HasType [] [] v (.arr U source) ∧
      F1.HasType [] [] v (.arr U declaration) ∧
      F1.HasType [] [] Term.identity U := by
  exact ⟨supplier_types.1, supplier_types.2, F1.polymorphicIdentity⟩

/- Raw de Bruijn readback: v applies x (var 2) to h y, and the client calls
   the computed expression f x twice. -/
theorem returned_function_dependency :
    v = Term.lam (.lam (.lam
      (.app (.var 2) (.app (.var 1) (.var 0))))) := by
  rfl

theorem two_calls_act_on_fx :
    client = Term.lam (.lam (.lam
      (.app (.app (.var 0) (Term.app (.var 2) (.var 1)))
        (Term.app (.var 2) (.var 1))))) := by
  rfl

/- Both high witnesses occur in one source trace, and the requested output
   types are genuinely different normal forms. -/
theorem high_witnesses_and_outputs_differ :
    ComputedInstanceControls.highArguments clientTrace =
        [high false, high true] ∧
      ¬ Conv (request false) (request true) := by
  exact source_choices

theorem output_difference_independent : ¬ Conv (request false) (request true) := by
  intro eq
  exact (by decide : request false ≠ request true)
    (ObserverPairs.same_normal
      ((ConversionKeys.isNormal_iff _).mp (by decide))
      ((ConversionKeys.isNormal_iff _).mp (by decide)) eq)

/- The same unreduced program has both source and first-order typings. -/
theorem complete_positive_control :
    HasType [] [] (program Term.identity) result ∧
      F1.HasType [] [] (program Term.identity) result := by
  constructor
  · exact source_at (F1.Embedding.hasType_embed F1.polymorphicIdentity)
  · exact lower_at F1.polymorphicIdentity

/- The fixed supplier/client theorem is stronger than one witness: every F₁
   witness at U is accepted by the same two declarations and result. -/
theorem fixed_client_scope :
    ∀ {w}, F1.HasType [] [] w U → F1.Typable (program w) := by
  intro w hw
  exact ⟨[], [], result, trivial, by simp, lower_at hw⟩

/- Erasing payloads are a separate boundary.  An inhabited payload works. -/
theorem erased_identity_positive :
    F1.Typable (program (ForwardingBoundary.discard Term.identity)) := by
  have hi : F1.Typable Term.identity :=
    ⟨[], [], U, trivial, by simp, F1.polymorphicIdentity⟩
  exact (payload_iff (u := Term.identity) (by decide)).1.mpr hi

/- A divergent payload still makes the wrapper reduce to I, but the exact
   F₁ typing would imply a typing of the payload and is therefore impossible. -/
theorem erased_loop_negative :
    Subject.Steps (ForwardingBoundary.discard loop) Term.identity ∧
      ¬ F1.Typable (program (ForwardingBoundary.discard loop)) := by
  constructor
  · exact ForwardingBoundary.discard_steps loop
  · intro h
    exact HeadNormalization.loop_not_typable
      ((payload_iff (u := loop) (by decide)).1.mp h)

/- The erasing family is equivalent to the full collapse conjecture.  Thus it
   does not settle the still-open joint inference problem for arbitrary V/W;
   it only identifies the exact boundary reached by this control. -/
theorem erasing_boundary_readback :
    (∀ m, Omega.Typable m → F1.Typable m) ↔
      ∀ {w}, HasType [] [] w U → F1.Typable (program w) :=
  collapse_iff_clients

end FrontierResearch.Lowering.ReviewReturned
