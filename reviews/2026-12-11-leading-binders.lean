import FrontierResearch.Lowering.OpenHeadSource
import FrontierResearch.Lowering.HeadNormalization

namespace LeadingBindersReview

open FrontierResearch FrontierResearch.Problem5 FrontierResearch.Problem5.Omega
open FrontierResearch.Lowering Subject LeadingBinders

/-- Under λx.λh.λj the body is h x (j x). -/
def two : Term := .app (.app (.var 1) (.var 2)) (.app (.var 0) (.var 2))

example : BareIdentity.requiredCount 0 (bind 2 two) = 2 ∧
    BareIdentity.requiredCount 0 (exposed 2 two) = 0 ∧
    FreeArgumentDemands.count 0 (bind 2 two) = 2 ∧
    FreeArgumentDemands.count 0 (exposed 2 two) = 0 := ⟨rfl,rfl,rfl,rfl⟩

private theorem id_typed : F1.Typable Term.identity :=
  ⟨[], [], _, trivial, by simp, F1.polymorphicIdentity⟩

/-- A real closed reduct supplies both premises of the restoration test. -/
theorem closed_two : F1.Typable (.app (.lam (bind 2 two)) Term.identity) := by
  have inner : F1.Typable (.app (.var 0) Term.identity) :=
    CriticalHead.free_spine 0 [Term.identity] (by simpa using id_typed)
  have red := CriticalHead.free_spine 1 [Term.identity, .app (.var 0) Term.identity]
    (by simpa only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] using And.intro id_typed inner)
  exact restore_identity (by decide) (CriticalHead.lambda_of_body (CriticalHead.lambda_of_body red))

/-- A free variable of u passes through two binders without being captured. -/
example : opened 2 two (.var 0) =
    .app (.lam (.app (.app (.var 2) (.var 0)) (.app (.var 1) (.var 0)))) (.var 2) := rfl

theorem open_operand : F1.Typable (.app (.lam (bind 2 two)) (.var 0)) := by
  have free : F1.Typable (.var 2) := CriticalHead.free_spine 2 [] (by simp)
  have inner : F1.Typable (.app (.var 0) (.var 2)) :=
    CriticalHead.free_spine 0 [.var 2] (by simpa using free)
  have red := CriticalHead.free_spine 1 [.var 2, .app (.var 0) (.var 2)]
    (by simpa only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] using And.intro free inner)
  exact restore (by decide) (CriticalHead.lambda_of_body (CriticalHead.lambda_of_body red))
    (CriticalHead.free_spine 0 [] (by simp))

private abbrev U := Rigid.unitTy
private theorem ku : F1.HasKind [] U .star := .all (.arr (.var rfl) (.var rfl))

private theorem delta : F1.HasType [] [] Term.selfApp (.arr U U) :=
  .lam ku (.app (.inst (.var rfl ku) ku) (.var rfl ku))

private def function : Term := .app (.lam Term.selfApp) Term.identity

/-- The unconsumed lambda and its proposed argument are each typable.
Supplying the argument produces a redex whose reduct is self-application of Δ. -/
theorem applied_boundary : F1.Typable function ∧ F1.Typable Term.selfApp ∧
    ¬ F1.Typable (.app function Term.selfApp) := by
  have d : F1.Typable Term.selfApp := ⟨[], [], _, trivial, by simp, delta⟩
  refine ⟨restore_identity (k := 1) (b := .app (.var 0) (.var 0)) (by decide) d, d, ?_⟩
  rintro ⟨k,g,t,first,wf,h⟩
  exact HeadNormalization.loop_not_typable ⟨k,g,t,first,wf,SubjectPreservation.typing_step h wf
    (.left (.beta Term.selfApp Term.identity))⟩

-- Source generation and the size drop are exercised on the very same
-- inhabited open program as F₁ reconstruction, including its free operand.
example : Omega.Typable (opened 2 two (.var 0)) :=
  OpenHeadSource.open_head_source 2 two (.var 0) (F1.Embedding.typable_embed open_operand)

example : LinearNormal.constructors (opened 2 two (.var 0)) + 2 =
    LinearNormal.constructors (.app (.lam (bind 2 two)) (.var 0)) := by decide

example {b u : Term} : ¬ SmallestWitness.MinimalBad (.app (.lam (.lam b)) u) :=
  OpenHeadSource.no_minimal 1 b u (by decide)

-- The open application is generalized at its root. Supplying the same free
-- variable to both restored parameters preserves that quantified result.
theorem exact_supplied : F1.HasType [] (CriticalDemands.context 1)
    (Splice.apps (.app (.lam (bind 2 (.var 0))) Term.identity) [.var 0,.var 0]) U := by
  have openTyping : F1.HasType [] (CriticalDemands.context 2 ++ CriticalDemands.context 1)
      (opened 2 (.var 0) Term.identity) U := by
    apply F1.HasType.gen
    have uKind : F1.HasKind [Kind.star] U .star := .all (.arr (.var rfl) (.var rfl))
    have idU : F1.HasType [Kind.star] (CriticalDemands.context 3) Term.identity U := .gen (.lam (.var rfl) (.var rfl (.var rfl)))
    exact .app (.lam uKind (.inst (.var (i := 1) (a := FreeHeadLowering.bottom) rfl (.all (.var rfl)))
      (.arr (.var (i := 0) rfl) (.var (i := 0) rfl)))) idU
  apply supply_exact (vs := [.var 0,.var 0]) (n := 1) openTyping
  intro v hv
  have eq : v = .var 0 := by simpa using hv
  subst v
  exact .var rfl (.all (.var rfl))

#print axioms exact_supplied

#print axioms closed_two
#print axioms open_operand
#print axioms applied_boundary

end LeadingBindersReview
