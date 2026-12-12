import FrontierResearch.Lowering.RoundPairSelf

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

-- A closed lambda returning a lambda. Applying it to itself returns
-- λh.h L. The sample also includes an open variable and a redex.
private abbrev L := Term.lam (.lam (.app x y))
private abbrev II := Term.app I I
private abbrev sample := [I, L, x, II]
open RoundPairSelf (Ready program scheme body)

private theorem identityReady : Ready I :=
  ⟨I,I,.refl _,.beta (.refl x) (.refl I) (by decide),rfl⟩

private theorem lambdaReady : Ready L :=
  ⟨L,.lam (.app x L),.refl _,
    .beta (.refl (.lam (.app x y))) (.refl L) (by decide),rfl⟩

private theorem varied : ∀ v ∈ sample, Ready v ∧ freeWidth v ≤ 1 := by
  intro v mem
  simp only [sample,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl
  · exact ⟨identityReady,by decide⟩
  · exact ⟨lambdaReady,by decide⟩
  · exact ⟨⟨x,xx,.refl _,.refl _,rfl⟩,by decide⟩
  · have step : Develop II I := .beta (.refl x) (.refl I) (by decide)
    exact ⟨⟨I,I,step,step,rfl⟩,by decide⟩

example : ∃ a b w, Develop (program sample) a ∧ Develop a b ∧
    Develop b w ∧ redexes w = 0 :=
  RoundPairSelf.three (by decide) (fun v mem => (varied v mem).1)

-- Δ is normal but fails the input condition. It would have to finish
-- Δ Δ in one non-erasing round.
example : ¬ Ready D := by
  rintro ⟨v,w,d,t,nf⟩
  have eq : D = v := by
    cases d with
    | lam db =>
      cases db with
      | app dl dr => cases dl; cases dr; rfl
  subst v
  have bad := NormalHead.normalDevelopment_complete t nf
  rw [show normalDevelopment (.app D D) = none by decide] at bad
  contradiction

-- Even a single call on I can genuinely require all three rounds.
private abbrev oneCall := program [I]
private abbrev midCall := Term.app x (.app D I)
private theorem forced (d : Develop oneCall u) : u = oneCall ∨ u = midCall := by
  have nf : redexes (body [I]) = 0 := rfl
  have fixed : ∀ {s t}, Develop s t → redexes s = 0 → s = t := by
    intro s t dev normal
    induction dev with
    | var => rfl
    | lam _ ih => exact congrArg Term.lam (ih normal)
    | app _ _ l r =>
      unfold redexes at normal
      rw [l (by omega), r (by omega)]
    | @beta b _ v _ =>
      change 1 + redexes b + redexes v = 0 at normal
      omega
  cases d with
  | app h a =>
    obtain rfl := (fixed h nf).symm
    obtain rfl := (fixed a rfl).symm
    exact .inl rfl
  | beta h a =>
    obtain rfl := (fixed h nf).symm
    obtain rfl := (fixed a rfl).symm
    exact .inr rfl

theorem notTwoRounds (p : Develop oneCall u) (q : Develop u w) : 0 < redexes w := by
  apply Nat.pos_of_ne_zero
  intro nf
  have test := normalDevelopment_complete q nf
  rcases forced p with rfl | rfl
  · rw [show normalDevelopment oneCall = none by decide] at test
    contradiction
  · rw [show normalDevelopment midCall = none by decide] at test
    contradiction

-- Apply each theorem to its actual hypotheses, including the new
-- final-parameter cases and a two-round example with no short path.
example : F1.Typable exampleTerm := RoundPair.typable witness.1 witness.2.1 witness.2.2
example : F1.Typable (.app (.lam mix) R) := RoundPair.typable mixed.1 mixed.2.1 mixed.2.2
example : F1.Typable ret := RoundPair.typable returned.1 returned.2.1 returned.2.2

private abbrev bot := FreeHeadLowering.bottom
example : F1.HasType [] [bot] D scheme ∧
    F1.HasType [] [scheme,bot] (body sample) bot :=
  RoundPairSelf.shared (k := 0) sample varied

example : F1.HasType [] [] (.lam (program sample)) (.arr bot bot) :=
  .lam (.all (.var rfl)) (RoundPairSelf.at_bottom (k := 0) sample varied)

example : F1.Typable oneCall := by
  apply RoundPairSelf.typable
  intro v mem
  obtain rfl := List.mem_singleton.mp mem
  exact identityReady

example : F1.Typable (program []) := RoundPairSelf.typable [] (by simp)
example (j : Nat) : F1.Typable (program (List.replicate j I)) := by
  apply RoundPairSelf.typable
  intro v mem
  rw [(List.mem_replicate.mp mem).2]
  exact identityReady

#print axioms RoundPair.typable
#print axioms RoundPair.self_input
#print axioms RoundPairSelf.shared
#print axioms RoundPairSelf.three
#print axioms RoundPairSelf.typable
#print axioms noPair
#print axioms notTwoRounds

end RoundPairReview
