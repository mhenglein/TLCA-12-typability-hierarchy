import FrontierResearch.Lowering.ThreeUniform

/-! An already normal value can still need two more rounds after it
is copied. The original application has the predicted type anyway. -/
namespace FrontierResearch.Lowering.ThreeDelay
open Problem5 Problem5.Omega Subject SingleRedex FixedOperator NormalHead
open FreeHeadLowering (bottom)
open Sweep (Path run)

def body : Term := .app (.var 0) (.var 0)
def value : Term := .lam (.lam (.app (.var 0) (.app (.var 1) (.var 0))))
def source : Term := .app (.lam body) value
def result : Term := .lam (.app (.var 0) (.lam (.app (.var 0) (.app (.var 1) (.var 0)))))

theorem three : Path 3 source result ∧ redexes result = 0 ∧ ¬ SelfSteps.Two source := by
  refine ⟨Sweep.trace 3 source,rfl,?_⟩
  rw [← Sweep.two_iff]
  decide

/-- Even with a normal body and argument, replacing the operand by
its normal image need not leave a one-round problem. -/
theorem delay : redexes body = 0 ∧ 0 < occurrences 0 body ∧ redexes value = 0 ∧
    Path 2 (inst body value) result ∧ redexes result = 0 ∧
    ¬ ∃ a, Path 2 value a ∧ redexes a = 0 ∧ Develop (inst body a) result := by
  refine ⟨rfl,by decide,rfl,Sweep.trace 2 (inst body value),rfl,?_⟩
  rintro ⟨a,p,nf,d⟩
  have eq : value = a := Sweep.optimal p nf
  subst a
  have h := Sweep.optimal (k := 1) (m := inst body value) (w := result)
    ⟨_,d,rfl⟩ rfl
  exact (by decide : run 1 (inst body value) ≠ result) h

private abbrev r := Ty.arr bottom bottom
private abbrev p := Ty.all .star (.arr (.arr (.var 0) (.var 0)) r)
private theorem kb : F1.HasKind d bottom .star := .all (.var rfl)
private theorem kr : F1.HasKind d r .star := .arr kb kb
private theorem kp : F1.HasKind d p .star := .all (.arr (.arr (.var rfl) (.var rfl)) kr)

/-- Declare the copied function once at ∀X.(X → X) → R. The left
occurrence takes X = R and the right one takes X = ⊥. -/
theorem exact_type : F1.HasType [] [] source (PairType.canonical result) := by
  have supplied : F1.HasType [] [] value p := by
    have kx : F1.HasKind [.star] (.var 0) .star := .var rfl
    have q : F1.HasType [.star] [bottom,.arr (.var 0) (.var 0)] (.var 0) bottom :=
      .var rfl kb
    exact .gen (.lam (.arr kx kx) (.lam kb
      (.app (.inst q (.arr kx kb)) (.app (.var rfl (.arr kx kx)) (.inst q kx)))))
  have x : F1.HasType [] [p] (.var 0) p := .var rfl kp
  have l : F1.HasType [] [p] (.var 0) (.arr (.arr r r) r) := .inst x kr
  have a : F1.HasType [] [p] (.var 0) (.arr r r) := .inst x kb
  exact .app (.lam kp (.app l a)) supplied

end FrontierResearch.Lowering.ThreeDelay
