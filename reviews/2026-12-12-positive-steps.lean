import FrontierResearch.Lowering.CriticalPositive
import FrontierResearch.Lowering.CriticalPositiveLimits

namespace PositiveStepsReview
open FrontierResearch FrontierResearch.Problem5 FrontierResearch.Lowering
open SingleRedex FixedOperator Subject CriticalPositiveCall ProbeSingleStep
open NormalHead (Develop)

private abbrev I := Term.identity
private abbrev D := Term.selfApp
private abbrev x := Term.var 0
private abbrev y := Term.var 1
private abbrev xx := Term.app x x
private abbrev root (b u : Term) := Term.app (.lam b) u

-- The calculation has no body or call-site parameter.
private abbrev bot := FreeHeadLowering.bottom
example : declaration I = Rigid.unitTy := rfl
example : declaration D = .arr bot bot := rfl
example : declaration x = bot := rfl
example : declaration Term.kestrel =
    .all .star (.arr (.var 0) (.arr bot (.var 0))) := rfl
example : declaration (.lam (.lam (.app y x))) =
    .arr bot (.arr bot bot) := rfl
example : declaration (.lam (.lam (.app x y))) =
    .all .star (.arr (.var 0) (.arr bot bot)) := rfl

-- The two directions of the probe are live even at the non-identity
-- operand Δ. Returning the parameter passes. Calling it fails.
example : redexes (inst x D) = 0 := (identity_test x xx rfl).mpr rfl
example : redexes (inst xx D) ≠ 0 := by
  exact fun h => (show redexes (inst xx I) ≠ 0 by decide) ((identity_test xx xx rfl).mp h)

-- Any number of nested calls, ending with the function itself as argument.
private def nested : Nat → Term
  | 0 => x
  | n+1 => .app x (nested n)

private theorem chain (j : Nat) :
    redexes (nested j) = 0 ∧ occurrences 0 (nested j) = j+1 ∧
    Develop (inst (nested j) I) I := by
  induction j with
  | zero => exact ⟨rfl,rfl,.refl I⟩
  | succ n ih =>
    obtain ⟨normal,uses,dev⟩ := ih
    refine ⟨?_,?_,?_⟩
    · change 0 + 0 + redexes (nested n) = 0
      rw [normal]
    · change 1 + occurrences 0 (nested n) = _
      omega
    · exact .beta (.refl x) dev (by decide)

theorem unbounded (j : Nat) : F1.Typable (root (nested j) I) :=
  parallel (chain j).1 rfl (chain j).2.2 rfl

-- λx.λh.h (x x) (x h). The same x receives a lambda and a neutral
-- argument. It is shifted under h, including the copy passed to itself.
private abbrev mixed := Term.lam (.app (.app x (.app y y)) (.app y x))
private abbrev mixedResult := Term.lam (.app (.app x I) x)
private theorem mixSteps : Develop (inst mixed I) mixedResult := by
  have a : Develop (.app I I) I := .beta (.refl x) (.refl I) (by decide)
  have b : Develop (.app I x) x := .beta (.refl x) (.refl x) (by decide)
  exact .lam (.app (.app (.refl x) a) b)

theorem mixedDeclaration :
    let p := declaration I
    F1.HasType [] [] I p ∧ ∃ t, F1.HasType [] [p] mixed t := by
  obtain ⟨hi,ok⟩ := uniform (n := 0) (b := mixed) (u := I) rfl rfl (by decide) (by decide)
  obtain ⟨t,typed,_⟩ := ok _ (of_develop mixSteps) rfl
  exact ⟨hi,t,typed⟩

-- A function that calls its parameter. Both arguments become neutral.
private abbrev active := Term.lam (.app y (.app y x))
private abbrev result := Term.lam (.app xx xx)
theorem activeParameter : F1.Typable (root active D) := by
  have inner : Develop (.app D x) xx := .beta (.refl xx) (.refl x) (by decide)
  have whole : Develop (inst active D) result := .lam (.beta (.refl xx) inner (by decide))
  exact parallel rfl rfl whole rfl

-- Open function λz.h z. Removing the surrounding binder during
-- substitution must not capture the free h.
private abbrev openFn := Term.lam (.app y x)
theorem openCalled : F1.Typable (root xx openFn) := by
  have hit : Hit (.app y x) openFn (inst xx openFn) (.app x openFn) := .beta
  exact created rfl rfl rfl hit rfl

-- A permitted erasure. The discarded argument is already normal.
private abbrev K := Term.lam I
theorem discardNormal : F1.Typable (root xx K) := by
  have r : Round (inst xx K) I := .beta (.refl I) (.refl K) (.inr rfl)
  exact round rfl rfl r rfl

-- Erasure can be needed in the new round, and a single positive
-- parallel round before substitution need not be enough.
example : NormalHead.normalDevelopment (inst xx K) = none := by decide
example : NormalHead.normalDevelopment (root xx I) = none := by decide

-- The first argument need not be normal when the binder is linear.
theorem onceOnly : F1.Typable (.app I (.app I I)) := by
  have s : Hit x (.app I I) (.app I (.app I I)) (.app I I) := .beta
  have t : Hit x I (.app I I) I := .beta
  exact CriticalPositive.typable s (by decide) t (by decide) rfl

-- The guard tests the developed argument. The input to K here is K K,
-- which becomes normal before K discards it.
example : 0 < redexes (.app K K) := by decide
theorem discardAfterWork : F1.Typable (root (.app x xx) K) := by
  have sub : Round (.app K K) I := .beta (.refl I) (.refl K) (.inr rfl)
  have r : Round (inst (.app x xx) K) I := .beta (.refl I) sub (.inr rfl)
  exact round rfl rfl r rfl

-- The first step creates precisely the second call.
theorem creates : F1.Typable (.app D I) := by
  have s : Hit xx I (.app D I) (.app I I) := .beta
  have t : Hit x I (.app I I) I := .beta
  exact CriticalPositive.typable s (by decide) t (by decide) rfl

-- An old call under a binder, in both orders. The outer x occurs twice.
private abbrev hxx := Term.app (.app x y) y
private abbrev hII := Term.app (.app x I) I
private abbrev oldBody := Term.lam (.app I hxx)
private abbrev oldInput := root oldBody I

theorem existing : F1.Typable oldInput := by
  have s : Hit oldBody I oldInput (.lam (.app I hII)) := .beta
  have t : Hit x hII (.lam (.app I hII)) (.lam hII) := .lam .beta
  exact CriticalPositive.typable s (by decide) t (by decide) rfl

theorem headLast : F1.Typable oldInput := by
  have a : Hit x hxx oldInput (root (.lam hxx) I) := .left (.lam (.lam .beta))
  have b : Hit (.lam hxx) I (root (.lam hxx) I) (.lam hII) := .beta
  exact CriticalPositive.typable a (by decide) b (by decide) rfl

-- The head contraction exposes a lambda to a trailing free variable.
theorem trailing : F1.Typable (.app (root (.lam hxx) I) x) := by
  have s : Hit (.lam hxx) I (.app (root (.lam hxx) I) x) (root hII x) := .left .beta
  have t : Hit hII x (root hII x) hII := .beta
  exact CriticalPositive.typable s (by decide) t (by decide) rfl

-- The two hits lie in different arguments of a variable under a binder.
private abbrev splitTerm := Term.lam (.app (.app x (.app I x)) (.app I x))
theorem split : F1.Typable splitTerm := by
  have s : Hit x x splitTerm (.lam (.app xx (.app I x))) := .lam (.left (.right .beta))
  have t : Hit x x (.lam (.app xx (.app I x))) (.lam (.app xx x)) := .lam (.right .beta)
  exact CriticalPositive.typable s (by decide) t (by decide) rfl

-- Omitting full normality admits two positive self-steps of the loop.
private abbrev loop := Term.app D D
example : Hit xx D loop loop ∧ 0 < occurrences 0 xx ∧
    Hit xx D loop loop ∧ 0 < redexes loop ∧ ¬ F1.Typable loop :=
  ⟨.beta,by decide,.beta,by decide,HeadNormalization.loop_not_typable⟩

#print axioms CriticalPositive.typable
#print axioms CriticalPositive.erases
#print axioms CriticalPositiveLimits.erase_first
#print axioms CriticalPositiveLimits.erase_second
#print axioms CriticalPositiveCall.identity_test
#print axioms CriticalPositiveCall.declaration_type
#print axioms CriticalPositiveCall.uniform
#print axioms unbounded
#print axioms mixedDeclaration
#print axioms activeParameter
#print axioms openCalled
#print axioms discardNormal
#print axioms CriticalPositiveLimits.unrestricted

end PositiveStepsReview
