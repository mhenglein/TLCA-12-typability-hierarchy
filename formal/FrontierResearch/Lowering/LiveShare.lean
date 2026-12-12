import FrontierResearch.Lowering.LiveEmbed

/-! A self-call admits an exact pair test. All witnesses use the same
minimal context of bottom declarations and the empty kind context. -/
namespace FrontierResearch.Lowering.LiveShare
open Problem5 Problem5.Omega Subject SubjectPreservation FixedOperator SingleRedex
open FreeHeadLowering (bottom)
open CriticalDemands (context Common Serves)
open SelfSteps (Three)
open LiveEmbed (ExactThree)

private theorem wf (n : Nat) : WellFormed [] (context n) :=
  fun _ mem => (List.mem_replicate.mp mem).2 ▸ F1.HasKind.all (.var rfl)

/-- In the contractum one copy serves as the function, the other as
its input. Their types are closed, with no extra quantifier overhead. -/
def Pair (a : Term) (p q : Ty) :=
  F1.HasType [] (context (freeWidth a)) a (.arr p q) ∧
  F1.HasType [] (context (freeWidth a)) a p

def Joined (a : Term) (p q : Ty) := Common (freeWidth a) a [.arr p q,p]

theorem copied : F1.Typable (.app a a) ↔ ∃ p q, Pair a p q := by
  constructor
  · intro h
    obtain ⟨_,typed⟩ := CriticalHead.common_context h (n := freeWidth a)
      (by simp [freeWidth])
    obtain ⟨p,q,l,r⟩ := SpliceFirst.app_parts typed rfl
    exact ⟨p,q,l,r⟩
  · rintro ⟨p,q,l,r⟩
    exact ⟨[],_,q,trivial,wf _,.app l r⟩

private theorem load (k : Nat) (h : Serves p t) :
    F1.HasType [] (p :: context k) (.var 0) t := by
  apply typing_rename h id
  intro i u look
  cases i with
  | zero => exact look
  | succ j => simp at look

theorem joined_pair (h : Joined a p q) : Pair a p q := by
  obtain ⟨t,ht,l⟩ := h
  have read : ∀ r ∈ [.arr p q,p], F1.HasType [] (context (freeWidth a)) a r := by
    intro r mem
    exact typing_inst (body := .var 0) (load _ (l r mem)) ht (wf _)
  exact ⟨read _ (by simp),read _ (by simp)⟩

theorem shared : F1.Typable (.app Term.selfApp a) ↔ ∃ p q, Joined a p q := by
  constructor
  · intro h
    obtain ⟨_,typed⟩ := CriticalHead.common_context h (n := freeWidth a)
      (by simp [Term.selfApp,freeWidth])
    obtain ⟨p,_,fn,arg⟩ := SpliceFirst.app_parts typed rfl
    obtain ⟨s,r,body,dom,_⟩ := F1Abstraction.arrow_view fn
    have supplied := F1.HasType.conv arg dom (F1.conv_wellKinded dom).2
    obtain ⟨d,c,l,x⟩ := SpliceFirst.app_parts body rfl
    have left : Serves s (.arr d c) := take_context l (n := 1) (by decide)
    have right : Serves s d := take_context x (n := 1) (by decide)
    exact ⟨d,c,s,supplied,by simpa using And.intro left right⟩
  · rintro ⟨p,q,t,h,read⟩
    have kt := F1.Boundary.typing_is_proper h
    have left := load (freeWidth a) (read (.arr p q) (by simp))
    have right := load (freeWidth a) (read p (by simp))
    exact ⟨[],_,q,trivial,wf _,.app (.lam kt (.app left right)) h⟩

/-- Requiring the copied program to type excludes failures that are
merely inherited from an untypable subterm. -/
def Clash (a : Term) := (∃ p q, Pair a p q) ∧ ∀ p q, Pair a p q → ¬ Joined a p q

theorem clash_iff : Clash a ↔
    F1.Typable (.app a a) ∧ ¬ F1.Typable (.app Term.selfApp a) := by
  rw [copied,shared]
  constructor
  · exact fun h => ⟨h.1,fun ⟨p,q,joined⟩ => h.2 p q (joined_pair joined) joined⟩
  · exact fun h => ⟨h.1,fun p q _ joined => h.2 ⟨p,q,joined⟩⟩

/-- Once copying alone accounts for a failure, the operand must itself
require three rounds. Its two separate typings are actual source proofs. -/
theorem necessary (path : Three (.app Term.selfApp a))
    (low : F1.Typable (.app a a)) (bad : ¬ F1.Typable (.app Term.selfApp a)) :
    ExactThree a ∧ F1.Typable a ∧ Clash a := by
  refine ⟨⟨LiveEmbed.operand_three path,?_⟩,FixedResultReduction.argument_typable low,
    clash_iff.mpr ⟨low,bad⟩⟩
  obtain ⟨_,_,w,d,h,r,nf⟩ := path
  exact fun two => bad (LiveTwo.two (w := w) ⟨_,d,_,h,_,r,rfl⟩ nf two)

/-- Separate a genuine self-call obstruction from all the other bodies.
The extra conjunction concerns only roots with body x x. -/
theorem split_iff : (∀ m, Three m → F1.Typable m) ↔
    (∀ {b a w}, ThreeRoot.Test b a w → b ≠ ThreeDelay.body →
      F1.Typable (.app (.lam b) a)) ∧
    (∀ {a w}, ThreeRoot.Test ThreeDelay.body a w → ExactThree a → ¬ Clash a) := by
  constructor
  · intro high
    exact ⟨fun h _ => ThreeRoot.typable_iff.mp high h,
      fun h _ clash => (clash_iff.mp clash).2 (ThreeRoot.typable_iff.mp high h)⟩
  · rintro ⟨other,self⟩
    apply ThreeRoot.typable_iff.mpr
    intro b a w h
    by_cases eq : b = ThreeDelay.body
    · subst b
      have triple : Three (.app Term.selfApp a) :=
        Sweep.three_iff.mp (Sweep.normal_iff.mpr ⟨w,h.1.1,h.1.2.1⟩)
      have low : F1.Typable (.app a a) := h.2.1 (.step (.beta _ _))
      apply Classical.byContradiction
      intro bad
      obtain ⟨exact3,_,clash⟩ := necessary triple low bad
      exact self h exact3 clash
    · exact other h eq

end FrontierResearch.Lowering.LiveShare
