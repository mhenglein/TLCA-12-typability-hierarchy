import FrontierResearch.Lowering.RoundPair

namespace RoundPairReview
open FrontierResearch FrontierResearch.Problem5 FrontierResearch.Lowering
open Subject SingleRedex FixedOperator NormalHead

private abbrev x := Term.var 0
private abbrev y := Term.var 1
private abbrev I := Term.identity
private abbrev D := Term.selfApp
private abbrev xx := Term.app x x
private abbrev R := Term.lam (.app I x)
private abbrev exampleTerm := Term.app D R

-- R has a reducible body. The first round duplicates it unchanged.
-- The second round develops the body and a second copy in parallel.
private theorem finishR : Develop (.app I x) x :=
  .beta (.refl x) (.refl x) (by decide)

theorem witness : Develop exampleTerm (.app R R) ∧
    Develop (.app R R) I ∧ redexes I = 0 :=
  ⟨.beta (.refl xx) (.refl R) (by decide),
   .beta finishR (.lam finishR) (by decide),rfl⟩

-- Independent check of the shortest ordinary path. Enumerate one
-- contraction at every site, including below every abstraction.
private def nextTerms : Term → List Term
  | .var _ => []
  | .lam b => (nextTerms b).map Term.lam
  | .app f u => (rootBeta (.app f u)).toList ++
      (nextTerms f).map (fun z => .app z u) ++
      (nextTerms u).map (fun z => .app f z)

private theorem listed (h : Step a b) : b ∈ nextTerms a := by
  induction h with
  | beta => simp [nextTerms,rootBeta]
  | lam _ ih => simp [nextTerms,ih]
  | left _ ih =>
    rw [nextTerms]
    exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem ih))
  | right _ ih =>
    rw [nextTerms]
    exact List.mem_append_right _ (List.mem_map_of_mem ih)

example : 0 < redexes exampleTerm := by decide
example : normalDevelopment exampleTerm = none := by decide

theorem noSingle (h : Step exampleTerm a) : 0 < redexes a := by
  have all : ∀ v ∈ nextTerms exampleTerm, 0 < redexes v := by decide
  exact all a (listed h)

theorem noPair (h : Step exampleTerm a) (k : Step a b) : 0 < redexes b := by
  have all : ∀ v ∈ nextTerms exampleTerm, ∀ u ∈ nextTerms v, 0 < redexes u := by decide
  exact all a (listed h) b (listed k)

theorem three : Step exampleTerm (.app D I) ∧ Step (.app D I) (.app I I) ∧
    Step (.app I I) I ∧ redexes I = 0 :=
  ⟨.right (.lam (.beta x x)),.beta xx I,.beta x I,rfl⟩

-- The first step places the still unfinished R under an extra binder.
-- One copy receives a lambda and another receives a neutral parameter.
private abbrev mix := Term.lam (.app (.app x (.app y y)) (.app y x))
private abbrev mid := Term.lam (.app (.app x (.app R R)) (.app R x))
private abbrev last := Term.lam (.app (.app x I) x)

theorem mixed : Develop (.app (.lam mix) R) mid ∧ Develop mid last ∧ redexes last = 0 := by
  have one : Develop (.app R x) x := .beta finishR (.refl x) (by decide)
  exact ⟨.beta (.refl mix) (.refl R) (by decide),
         .lam (.app (.app (.refl x) witness.2.1) one),rfl⟩

-- Generalization of a returned parameter survives two additional
-- lambdas and a contraction in the first round.
private abbrev z := Term.var 2
private abbrev ret := Term.lam (.lam (.lam (.app I z)))
private abbrev retBody := Term.lam (.lam z)
theorem returned : Develop ret (.lam retBody) ∧ Develop (.lam retBody) (.lam retBody) ∧
    redexes (.lam retBody) = 0 :=
  ⟨.lam (.lam (.lam (.beta (.refl x) (.refl z) (by decide)))),.refl _,rfl⟩

end RoundPairReview
