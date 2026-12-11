import FrontierResearch.Lowering.ParallelHead

namespace ParallelHeadReview
open FrontierResearch FrontierResearch.Problem5 FrontierResearch.Problem5.Omega
open FrontierResearch.Lowering Subject ParallelHead CriticalDemands FreeOperand

private abbrev bot := FreeHeadLowering.bottom
private abbrev U := Rigid.unitTy
private abbrev z : Term := .var 1
private abbrev seed := Term.app Term.identity z
private abbrev dup := Term.lam (.app (.var 0) (.var 0))
private abbrev program := Term.app dup seed
private theorem ku : F1.HasKind d U .star := .all (.arr (.var rfl) (.var rfl))
private theorem kb : F1.HasKind d bot .star := .all (.var rfl)

private theorem source : F1.HasType [] (context 2) program U := by
  have x : F1.HasType [] (U :: context 2) (.var 0) U := .var rfl ku
  have du : F1.HasType [] (context 2) dup (.arr U U) := .lam ku (.app (.inst x ku) x)
  have arg : F1.HasType [] (context 2) seed U :=
    .app (.lam ku (.var rfl ku)) (.inst (.var rfl kb) ku)
  exact .app du arg

-- Two reductions suffice. No single ordinary step exposes any head name.
example : (∀ v, Step program v → headIndex v = none) ∧
    Round program (.app z z) ∧ F1.HasType [] (context 2) program bot := by
  refine ⟨?_, .beta (.app .var .var) (.beta .var .var), ?_⟩
  · intro v step
    cases step with
    | beta => rfl
    | right => rfl
    | left inside =>
      cases inside with
      | lam body =>
        cases body with
        | left impossible | right impossible => cases impossible
  · exact retype (.beta (.app .var .var) (.beta .var .var)) (i := 1) rfl source
      (by simp [SubjectPreservation.WellFormed,context]; exact kb) (.var rfl kb) kb

-- A round may erase an argument even when that argument itself contains a redex.
example : origin (.app (.lam (.var 2)) seed) = some 1 := rfl

-- A callable lambda exposed by reducing its operator is a new redex.
private abbrev fresh : Term := .app (.app Term.identity Term.identity) z
example : (∀ v i, Round fresh v → headIndex v ≠ some i) ∧
    Steps fresh z ∧ F1.HasType [] (context 2) fresh bot := by
  refine ⟨fun v i r seen => ?_, .cons (.left (.beta _ _)) (.cons (.beta _ _) (.refl _)), ?_⟩
  · have impossible := origin_iff.mpr ⟨v,r,seen⟩
    cases (show (none : Option Nat) = some i from impossible)
  · have middle : F1.HasType [] (context 2) (.app Term.identity Term.identity) U :=
      .app (.lam ku (.var rfl ku)) (.gen (.lam (.var rfl) (.var rfl (.var rfl))))
    exact .app (.inst middle kb) (.var rfl kb)

-- In a non-uniform context the selected name can obtain bottom by instantiation.
-- The other free variable has a closed rigid declaration and stays usable.
private abbrev twoAll := Ty.all .star bot
example : F1.HasType [] [U,twoAll] (.app (.var 1) Term.identity) U := by
  have ka : F1.HasKind [] twoAll .star := .all kb
  have name : F1.HasType [] [U,twoAll] (.var 1) bot := .inst (.var rfl ka) ku
  have old : F1.HasType [] [U,twoAll] (.app (.var 1) Term.identity) bot :=
    .app (.inst name (.arr ku kb)) (.gen (.lam (.var rfl) (.var rfl (.var rfl))))
  exact retype (Round.refl _) (i := 1) rfl old
    (by intro a mem; simp at mem; rcases mem with rfl | rfl; exact ku; exact ka) name ku

end ParallelHeadReview
