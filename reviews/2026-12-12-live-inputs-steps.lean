import FrontierResearch.Lowering.ProbeSingleLocal

namespace LiveStepReview
open FrontierResearch FrontierResearch.Problem5 FrontierResearch.Problem5.Omega
open FrontierResearch.Lowering ProbeSingleStep ProbeSingleLoss ProbePadding
open SingleRedex SubjectPreservation
private abbrev U := Rigid.unitTy
private theorem ku : F1.HasKind d U .star := .all (.arr (.var rfl) (.var rfl))
private theorem wf : WellFormed [] [] := by simp [WellFormed]
private abbrev dup := Term.app (.var 0) (.var 0)
private def call := Term.app Term.selfApp (.var 0)

-- Two uses under a lambda. The substitution identifies slots, while
-- the inverse derivation keeps the polymorphic declaration at each slot.
theorem repeated :
    F1.HasType [] [] (.lam call) (.all .star (.arr U U)) := by
  have e : Hit dup (.var 0) (.lam call) Term.selfApp := .lam .beta
  have x : F1.HasType [.star] [U] (.var 0) U := .var rfl ku
  exact variable_restore e wf (by decide) (.gen (.lam ku (.app (.inst x ku) x)))

-- Erasing a free variable can shorten the required term context.
private def drop := Term.app (.lam Term.identity) (.var 2)
private theorem discard : Hit Term.identity (.var 2) drop Term.identity := .beta
theorem scope :
    F1.HasType [] [] Term.identity U ∧
    (¬ F1.HasType [] [] drop U) ∧ F1.Typable drop := by
  have old := IdentityOperator.id_first [] []
  refine ⟨old,?_,(variable_iff discard).mpr ⟨[],[],_,trivial,wf,old⟩⟩
  intro bad
  have bound := source_scope (F1.Embedding.hasType_embed bad)
  exact (by decide : ¬ freeWidth drop ≤ ([] : List Ty).length) bound

-- (λx.x x y) I and (λx.y) (y y) each meet one remaining syntactic
-- alternative, yet both whole lambdas have real singleton witnesses.
private def applyY := Term.app dup (.var 1)
private def many := Term.app (.lam applyY) Term.identity
private def erase := Term.app (.lam (.var 1)) dup

example : ProbeSingle.allowed many = false := rfl
example : ProbeSingle.allowed erase = false := rfl
example : Hit applyY Term.identity (.lam many) (.lam
    (.app (.app Term.identity Term.identity) (.var 0))) := .lam .beta
example : Hit (.var 1) dup (.lam erase) Term.identity := .lam .beta
example : Hard applyY Term.identity := ⟨(fun _ ne => by cases ne),.inl (by decide)⟩
example : Hard (.var 1) dup := ⟨(fun _ ne => by cases ne),.inr ⟨rfl,by decide⟩⟩

private theorem lift (h : F1.HasType [.star] [U] b U) : Small (.lam b) :=
  ⟨.star,inferInstance,.all .star (.arr U U),.gen (.lam ku h),U,U,.refl,_,_,.refl⟩

theorem duplicate : Small (.lam many) := by
  have x : F1.HasType [.star] [U,U] (.var 0) U := .var rfl ku
  have xx : F1.HasType [.star] [U,U] dup U := .app (.inst x ku) x
  exact lift (.app (.lam ku (.app (.inst xx ku) (.var (i := 1) rfl ku)))
    (IdentityOperator.id_first _ _))

theorem erasing : Small (.lam erase) := by
  have x : F1.HasType [.star] [U] (.var 0) U := .var rfl ku
  exact lift (.app (.lam ku (.var (i := 1) rfl ku)) (.app (.inst x ku) x))

open ProbeSingleLocal
open FreeHeadLowering (bottom)

-- Under λy the application h y calls a globally free h, while y is
-- passed as a value. Give y a rigid type variable under generalization.
private def hy := Term.app (.var 1) (.var 0)
private def source := Term.lam (.app Term.selfApp hy)
private def after := Term.lam (.app hy hy)
private theorem atOne : AtDepth dup hy 1 source after := .lam .beta
private theorem kb : F1.HasKind d bottom .star := .all (.var rfl)
theorem nested : F1.HasType [] [bottom] source U := by
  have x : F1.HasKind [.star] (.var 0) .star := .var rfl
  have h : F1.HasType [.star] [.var 0,bottom] (.var 1) bottom := .var rfl kb
  have arg : F1.HasType [.star] [.var 0,bottom] hy bottom :=
    .app (.inst h (.arr x kb)) (.var rfl x)
  have old : F1.HasType [] [bottom] after U :=
    .gen (.lam x (.app (.inst arg (.arr kb x)) arg))
  apply restore atOne rfl (by simp [hy,passive]) (.inr ⟨_,_,rfl⟩)
    (by simpa [WellFormed] using (kb (d := []))) (by decide) _ old
  intro i lt _
  have z : i = 0 := by simp at lt; omega
  subst i; rfl

-- The protected index moves under z. The operator z is unprotected.
private def inner := Term.lam (.app (.var 0) (.var 1))
theorem passed : F1.HasType [] [] (.lam (.app (.lam (.var 1)) inner)) U := by
  have e : AtDepth (.var 1) inner 1 (.lam (.app (.lam (.var 1)) inner)) Term.identity :=
    .lam .beta
  exact restore e rfl (by simp [inner,passive,shift]) (.inl rfl) wf
    (by decide) (by simp [Outside]) (IdentityOperator.id_first [] [])

example : ¬ passive (· < 1) dup := by simp [passive]
example : ¬ passive (· < 1) (.lam (.app (.var 1) (.var 0))) := by
  simp [passive,shift]
example : Required 1 (.var 1) dup := .inl (by simp [passive])
example : Required 1 applyY Term.identity := .inr ⟨by decide,_,rfl⟩

#print axioms nested
#print axioms passed
#print axioms ProbeSingleLocal.collapse_iff
#print axioms ProbeSingleLocal.one_iff
#print axioms repeated
#print axioms scope
#print axioms duplicate
#print axioms erasing
#print axioms ProbeSingleStep.collapse_iff
#print axioms ProbeSingleLoss.one_iff
end LiveStepReview
