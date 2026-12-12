import FrontierResearch.Lowering.ProbeSingleDevelop

namespace SingletonDevelopmentReview
open FrontierResearch FrontierResearch.Problem5 FrontierResearch.Lowering
open ProbeSingleStep ProbeSingleDevelop ProbePadding SingleRedex
private abbrev I := Term.identity
private abbrev y := Term.var 0
private abbrev yy := Term.app y y

-- λy.(λx.x x y) (y y) uses the argument twice and also
-- calls the enclosing y. The earlier sufficient test rejects it.
private abbrev op := Term.app yy (.var 1)
private abbrev twice := Term.app (.lam op) yy
example : ProbeSingle.allowed twice = false := rfl
example : ProbeSingleLocal.Required 1 op yy := .inl (by simp [ProbeSingleLocal.passive])
theorem duplicated : Fits [.star] [] [] (.lam twice) := by
  have step : Hit op yy twice (.app (.app yy yy) y) := .beta
  exact single rfl step rfl rfl

-- Two nested contractions. I y returns y, which keeps its
-- parameter type and can be used as both operator and argument.
private abbrev nested := Term.app Term.selfApp (.app I y)
example : redexes nested = 2 := rfl
theorem simultaneous : Fits [.star] [] [] (.lam nested) := by
  have ok : NormalHead.normalDevelopment nested = some yy := by decide
  obtain ⟨dev,norm⟩ := NormalHead.normalDevelopment_sound ok
  exact parallel rfl dev norm

-- The non-erasing development test refuses this contraction.
private abbrev dropped := Term.app (.lam (.var 1)) yy
example : NormalHead.normalDevelopment dropped = none := by decide
theorem erased_call : Fits [.star] [] [] (.lam dropped) :=
  single rfl (show Hit (.var 1) yy dropped y from .beta) rfl rfl

-- A redex in operator position, below the outer lambda.
theorem in_function : Fits [.star] [] [] (.lam (.app (.app I y) y)) :=
  single rfl (show Hit y y (.app (.app I y) y) yy from .left .beta) rfl rfl

-- λy.h ((λx.y) v). The reduct is the open normal term λy.h y
-- for *every* v. Its typing alone cannot type the original.
private def subject (v : Term) := Term.lam (.app (.var 1) (.app (.lam (.var 1)) v))
private abbrev result := Term.lam (.app (.var 1) y)
private theorem hit (v : Term) : Hit (.var 1) v (subject v) result :=
  .lam (.right .beta)
example : redexes (.app I y) = 1 ∧ freeWidth (.app I y) = 1 := by decide

theorem actual : F1.Typable (subject (.app I y)) := by
  have old : F1.Typable (.app I y) :=
    (variable_iff (show Hit y y (.app I y) y from .beta)).mpr (normal_typable rfl)
  exact (normal_iff (hit _) rfl).mpr old

theorem divergent : F1.Typable result ∧
    ¬ F1.Typable (subject (.app Term.selfApp Term.selfApp)) :=
  ⟨normal_typable rfl,fun h => HeadNormalization.loop_not_typable
    ((normal_iff (hit _) rfl).mp h)⟩

#print axioms duplicated
#print axioms simultaneous
#print axioms erased_call
#print axioms in_function
#print axioms actual
#print axioms divergent
#print axioms ProbeSingleDevelop.critical
#print axioms ProbeSingleDevelop.further
end SingletonDevelopmentReview
