import FrontierResearch.Lowering.CriticalDemands

namespace IndependentCriticalReview

open FrontierResearch
open FrontierResearch.Problem5
open FrontierResearch.Problem5.Omega
open FrontierResearch.Lowering
open FrontierResearch.Lowering.CriticalDemands
open FrontierResearch.Lowering.CriticalHead
open FrontierResearch.Lowering.FixedOperator
open FrontierResearch.Lowering.Subject
open FrontierResearch.Lowering.Splice

/- A body with two marked uses of the outer variable, but with an inner
   term binder.  After substitution by I, the reduced term is
   λy. I (I y), followed by one trailing application to I. -/
private abbrev U : Ty := .all .star (.arr (.var 0) (.var 0))
private abbrev I : Term := .identity
private abbrev binderBody : Term :=
  .lam (.app (.var 1) (.app (.var 1) (.var 0)))

private theorem u_kind (d : List Kind) : F1.HasKind d U .star :=
  .all (.arr (.var rfl) (.var rfl))

private theorem i_type (d : List Kind) (g : List Ty) :
    F1.HasType d g I U :=
  .gen (.lam (.var rfl) (.var rfl (.var rfl)))

private theorem reduced_type (d : List Kind) :
    F1.HasType d [] (Splice.apps (Subject.inst binderBody I) [I]) U := by
  have y : F1.HasType d [U] (.var 0) U := .var rfl (u_kind d)
  have i_fun : F1.HasType d [U] I (.arr U U) :=
    .inst (i_type d [U]) (u_kind d)
  have iy : F1.HasType d [U] (.app I (.var 0)) U := .app i_fun y
  have iiy : F1.HasType d [U] (.app I (.app I (.var 0))) U := .app i_fun iy
  have lam : F1.HasType d [] (.lam (.app I (.app I (.var 0)))) (.arr U U) :=
    .lam (u_kind d) iiy
  have applied : F1.HasType d [] (.app (.lam (.app I (.app I (.var 0)))) I) U :=
    .app lam (i_type d [])
  exact applied

private theorem generalized_reduced_type :
    F1.HasType [] [] (Splice.apps (Subject.inst binderBody I) [I]) (.all .star U) := by
  apply F1.HasType.gen
  simpa using (reduced_type [.star])

private theorem original_type :
    F1.HasType [] []
      (Splice.apps (.app (.lam binderBody) I) [I]) (.all .star U) := by
  apply F1.HasType.gen
  have x : F1.HasType [.star] [U] (.var 0) U := .var rfl (u_kind [.star])
  have x_fun : F1.HasType [.star] [U, U] (.var 1) (.arr U U) :=
    .inst (.var (i := 1) rfl (u_kind [.star])) (u_kind [.star])
  have y : F1.HasType [.star] [U, U] (.var 0) U := .var rfl (u_kind [.star])
  have xy : F1.HasType [.star] [U, U] (.app (.var 1) (.var 0)) U := .app x_fun y
  have xxy : F1.HasType [.star] [U, U]
      (.app (.var 1) (.app (.var 1) (.var 0))) U := .app x_fun xy
  have body : F1.HasType [.star] [U]
      (.lam (.app (.var 1) (.app (.var 1) (.var 0)))) (.arr U U) :=
    .lam (u_kind [.star]) xxy
  have outer : F1.HasType [.star] [] (.lam binderBody) (.arr U (.arr U U)) := by
    simpa [binderBody] using (F1.HasType.lam (u_kind [.star]) body)
  have once : F1.HasType [.star] [] (.app (.lam binderBody) I) (.arr U U) :=
    .app outer (i_type [.star] [])
  have twice : F1.HasType [.star] []
      (.app (.app (.lam binderBody) I) I) U := .app once (i_type [.star] [])
  simpa [Splice.apps] using twice

theorem marked_binder_generalized_trailing :
    ∃ xs : List Ty,
      xs.length = 2 ∧
      Reads 0 binderBody I [] [I] (.all .star U) xs ∧
      F1.HasType [] [] (Splice.apps (Subject.inst binderBody I) [I]) (.all .star U) := by
  obtain ⟨xs, read⟩ := requests_of_reduct (n := 0) (b := binderBody) (u := I)
    (d := []) (vs := [I]) (t := .all .star U) generalized_reduced_type
  have result := read.result (d := []) (n := 0) (u := I) trivial
  have count : occurrences 0 binderBody = 2 := by
    decide
  refine ⟨xs, result.1.trans count, read, read.reduct⟩

theorem original_iff_replays_marked_client :
    F1.HasType [] []
        (Splice.apps (.app (.lam binderBody) I) [I]) (.all .star U) ↔
      ∃ xs : List Ty,
        Reads 0 binderBody I [] [I] (.all .star U) xs ∧
        Common 0 I xs :=
  original_iff (n := 0) (b := binderBody) (u := I) (vs := [I])
    (d := []) (t := .all .star U) trivial

theorem concrete_original_typing_replays :
    ∃ xs : List Ty,
      Reads 0 binderBody I [] [I] (.all .star U) xs ∧ Common 0 I xs := by
  exact (original_iff_replays_marked_client).mp original_type

theorem variable_head_negative_with_trailing_args :
    ¬ CriticalHead.Critical
      (Splice.apps (.app (.lam (.var 0)) (Splice.apps (.var 0) [I])) [Term.kestrel]) :=
  free_operand_never_critical (.var 0) 0 [I] [Term.kestrel]

#print axioms FrontierResearch.Lowering.CriticalDemands.original_iff
#print axioms FrontierResearch.Lowering.CriticalDemands.critical_family
#print axioms FrontierResearch.Lowering.CriticalDemands.critical_two_requests
#print axioms FrontierResearch.Lowering.CriticalDemands.exists_conflicting_pair
#print axioms FrontierResearch.Lowering.CriticalDemands.free_operand_never_critical
#print axioms FrontierResearch.Lowering.CriticalDemands.Reads.reduct
#print axioms IndependentCriticalReview.marked_binder_generalized_trailing
#print axioms IndependentCriticalReview.original_iff_replays_marked_client
#print axioms IndependentCriticalReview.concrete_original_typing_replays
#print axioms IndependentCriticalReview.variable_head_negative_with_trailing_args

end IndependentCriticalReview
