import FrontierResearch.Lowering.ProbeSingleRedex
import FrontierResearch.Lowering.ProbeLiveTwice

namespace LiveRetypingReview
open FrontierResearch FrontierResearch.Problem5 FrontierResearch.Problem5.Omega
open FrontierResearch.Lowering ProbePadding ProbeSingleRedex
open ProbeLiveTwice (U twice)
open Rigid (unary)

private theorem ku : F1.HasKind d U .star := .all (.arr (.var rfl) (.var rfl))
private theorem wf : SubjectPreservation.WellFormed [] [] := by
  simp [SubjectPreservation.WellFormed]

example : ProbeSingle.test twice = true := rfl
example : Fits [unary,.star] [] [] twice :=
  ProbeSingle.normal rfl rfl ⟨inferInstance,inferInstance,trivial⟩ (by decide)
example : Fits [unary] [] [] Term.kestrel :=
  ProbeSingle.normal rfl rfl ⟨inferInstance,trivial⟩ (by decide)

-- In λy.I (y y) the operand of I keeps its old type, but its
-- variable head permits both occurrences of y to change declaration.
private abbrev body := Term.app (.var 0) (.var 0)
private def hit := Term.app Term.identity body
example : ProbeSingle.test (.lam hit) = true := rfl
example : SingleRedex.redexes (.lam hit) = 1 := rfl

theorem accepted : Fits [unary] [] [] (.lam hit) := by
  have v : F1.HasType [] [U] (.var 0) U := .var rfl ku
  have yy : F1.HasType [] [U] body U := .app (.inst v ku) v
  have id := F1.HasType.inst (IdentityOperator.id_first [] [U]) ku
  have h : F1.HasType [] [] (.lam hit) (.arr U U) :=
    .lam ku (.conv (.app id yy) (.refl ku) ku)
  exact ProbeSingle.fit ⟨inferInstance,trivial⟩ (by decide) rfl h

-- In λy.I y the bare y is strict. Failure of the test is inconclusive.
private def miss := Term.app Term.identity (.var 0)
example : ProbeSingle.test (.lam miss) = false := rfl
theorem rejected : Fits [.star] [] [] (.lam miss) := by
  have k := F1.HasKind.arr (ku (d := [])) ku
  have raw : Fits [] [] [] (.lam miss) :=
    ⟨_,.lam k (.app (.lam k (.var rfl k)) (.var rfl k)),_,_,.refl,_,_,.refl⟩
  exact pad (l := []) (u := [.star]) wf raw trivial ⟨inferInstance,trivial⟩

-- Neither direction of the reduction is vacuous. Δ needs at least
-- one slot and is accepted. Its encoding is rejected and has the same minimum.
theorem delta :
    Fits [.star] [] [] (wrap (encode body)) ∧
    ¬ Fits [] [] [] (wrap (encode body)) ∧
    ProbeSingle.test (wrap (encode body)) = false ∧
    SingleRedex.redexes (wrap (encode body)) = 1 := by
  have h : Fits [.star] [] [] Term.selfApp :=
    ProbeSingle.normal rfl rfl ⟨inferInstance,trivial⟩ (by decide)
  obtain ⟨cl,n⟩ := payload (b := body) h
  obtain ⟨_,one,_,_,rejected⟩ := shape cl n
  refine ⟨(fits_iff wf).mpr h,?_,rejected,one⟩
  intro bad
  obtain ⟨_,typed,pair⟩ := (fits_iff wf).mp bad
  exact ProbeSelfObstruction.impossible (F1.Embedding.hasType_embed typed) pair

-- Exercise exact retyping with an open payload, a real free variable
-- and a generalization outside the lambda.
theorem open_result :
    F1.HasType [] [U] (wrap (encode (.var 1))) (.all .star (.arr (.var 0) U)) :=
  (exact_iff (by simpa [SubjectPreservation.WellFormed] using (ku (d := [])))).mpr
    (.gen (.lam (.var rfl) (.var rfl ku)))

example (a b : Ty) : ProbeMixed.kept ProbeSingle.test 0
    (.lam (.app (.app (.var 0) (.var 1)) (.app (.var 1) Term.selfApp))) [a,b] = [a] := rfl

#print axioms accepted
#print axioms rejected
#print axioms delta
#print axioms open_result
#print axioms ProbeSingle.critical
#print axioms ProbeSingleRedex.reduction
end LiveRetypingReview
