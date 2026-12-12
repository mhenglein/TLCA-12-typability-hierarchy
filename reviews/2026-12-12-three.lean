import FrontierResearch.Lowering.ThreeRoot

/-! From formal/ run
  lake build FrontierResearch.Lowering.ThreeRoot
  lake env lean -t 0 ../reviews/2026-12-12-three.lean
-/
namespace ThreeClient
open FrontierResearch FrontierResearch.Problem5 FrontierResearch.Problem5.Omega
open FrontierResearch.Lowering Subject SingleRedex NormalHead FixedOperator
open Sweep (run Path)
open ThreeDelay (source body value result)
open ThreeUniform (Uniform)
open ThreeCore (Last AnyType)
open FreeHeadLowering (bottom)

private abbrev x := Term.var 0
private abbrev I := Term.identity
private abbrev D := Term.selfApp
private abbrev erasure := Term.app (.lam I) I

-- Zero, an idle first round, an erasure and a self-loop.
example : Path 0 I I := rfl
example : Path 2 (.app I I) I ∧ run 1 (.app I I) = I :=
  ⟨⟨_,.refl _,_,.beta (.var 0) (.refl _) (by decide),rfl⟩,rfl⟩
example : ¬ SelfSteps.Three erasure := by rw [← Sweep.three_iff]; decide
example : ¬ SelfSteps.Three (.app D D) := by rw [← Sweep.three_iff]; decide
example : TermCandidates.Strong source := SweepStrong.strong ThreeDelay.three.1 rfl
example (s : Step source n) : Path 3 n result := SweepSafe.keep ThreeDelay.three.1 rfl s

-- Write the answer independently. In particular the leading q is still
-- present after the inner U q contracts.
example : run 1 source = .app value value ∧
    run 2 source = .lam (.app x (.app value x)) ∧
    run 3 source = .lam (.app x (.lam (.app x (.app (.var 1) x)))) :=
  ⟨rfl,rfl,rfl⟩
example : F1.HasType [] [] source (.arr bottom bottom) := ThreeDelay.exact_type

private theorem stopped (nf : redexes m = 0) (s : Step m n) : False := by
  induction s with
  | beta => exact (NestDepth.app_nf nf).1 _ rfl
  | lam _ ih => exact ih nf
  | left _ ih => exact ih (NestDepth.app_nf nf).2.1
  | right _ ih => exact ih (NestDepth.app_nf nf).2.2

private theorem only (s : Step source n) : n = .app value value := by
  cases s with
  | beta => rfl
  | left h | right h => exact (stopped rfl h).elim

private theorem small (h : CriticalHead.Below n source) : redexes (run 2 n) = 0 := by
  cases h with
  | step s => rw [only s]; rfl
  | function | argument => rfl

private theorem test (lift : ∀ {m w}, Uniform m w → redexes w = 0 → P m w) :
    Last P source result := by
  have pass : ThreeCore.BelowPass P source :=
    by intro n h w p nf; exact lift (ThreeCore.two_good p nf (small h)) nf
  exact ⟨ThreeDelay.three.1,rfl,by decide,pass,
    fun s => pass (.step s) (SweepSafe.keep ThreeDelay.three.1 rfl s) rfl⟩

-- Neither set of last-step premises is vacuous. A candidate need not fail.
theorem exact_candidate : Last Uniform source result ∧ ThreeCore.Copies source ∧
    ThreeCore.Early source := by
  refine ⟨test (fun h _ => h),?_,⟨_,_,body,rfl,rfl⟩⟩
  intro b a n e
  cases e with
  | beta => exact ⟨by decide,fun _ h => by cases h⟩
  | left h | right h => exact (stopped rfl h.step).elim

theorem any_candidate : Last AnyType source result ∧ ThreeCore.Hard source ∧
    ThreeCore.Redex source := by
  refine ⟨test ?_,?_,⟨body,value,[],rfl⟩⟩
  · intro m w h nf
    refine ⟨[],_,_,trivial,?_,ThreeUniform.standard h nf⟩
    intro t mem
    rw [(List.mem_replicate.mp mem).2]
    exact .all (.var rfl)
  · intro b a k n e
    cases e with
    | beta => exact ⟨by decide,(fun _ h => by cases h),fun _ => .inr ⟨by decide,_,rfl⟩⟩
    | left h | right h => exact (stopped rfl h.hit.step).elim

theorem bare_candidate : ThreeSpine.Bare body value result ∧ Uniform (inst body value) result :=
  ⟨⟨ThreeDelay.three.1,rfl,by decide,by decide,fun _ h => by cases h⟩,
    exact_candidate.1.2.2.2.2 (.beta _ _)⟩

-- Nonempty trailing spine. Check the moved program against the old endpoint.
private abbrev applied := Term.app source x
example : Path 3 (.app (.lam (CriticalSpine.inside body [x])) value) (run 3 applied) :=
  ThreeSpine.move (b := body) (a := value) (vs := [x]) (Sweep.trace 3 applied)
    (by decide) (by decide)

-- A kind variable stays open, and the shifted trailing argument keeps
-- the arrow X → Y. A bare bottom-context result would not check this.
private abbrev X := Ty.var 0
private abbrev Y := Ty.var 1
private abbrev f := Ty.arr X Y
private abbrev B := Term.lam (.app x (.var 1))
example : F1.HasType [.star,.star] [f,X]
    (.app (.app (.lam B) (.var 1)) x) Y := by
  have kx : F1.HasKind [.star,.star] X .star := .var rfl
  have kf : F1.HasKind [.star,.star] f .star := .arr kx (.var rfl)
  apply CriticalSpine.reflect_exact (b := B) (vs := [x]) (u := .var 1)
  exact .app (.lam kx (.app (.lam kf (.app (.var rfl kf) (.var rfl kx)))
    (.var rfl kf))) (.var rfl kx)

-- Open instantiation of the endpoint theorem. The passive variable
-- keeps X even though there is a contraction before it is returned.
example : F1.HasType [.star] [X] (.app I x) X := by
  have h : Uniform (.app I x) x :=
    ThreeUniform.uniform_iff.mp ThreeUniform.two (Sweep.trace 2 (.app I x)) rfl
  exact h (d := [.star]) (g := [X]) (by
    intro t mem
    rw [List.mem_singleton.mp mem]
    exact .var rfl) (by decide) ⟨rfl,by simp [UniformArrowOperand.calls]⟩

-- The sharpened test discards the earlier candidate without assuming
-- it ever received an Fω typing.
example : F1.Typable source := ThreeRoot.self (a := value) ThreeDelay.three.1 rfl rfl
example : ¬ ThreeRoot.Test body value result := by
  intro h
  exact h.2.2.2.2.2.2 rfl rfl

example : F1.Typable (.app D (.app x I)) := by
  exact ThreeRoot.self (Sweep.trace 3 (.app D (.app x I))) (by decide) rfl

-- Read the two reductions back against raw paths.
example (bare : ∀ {b a w}, ThreeSpine.Bare b a w → Uniform (inst b a) w →
    Uniform (.app (.lam b) a) w)
    (first : Develop m n) (second : Develop n u) (last : Develop u w) (nf : redexes w = 0) :
    F1.HasType [] (CriticalDemands.context (freeWidth m)) m (PairType.canonical w) :=
  ThreeSpine.exact_iff.mpr bare ⟨_,first,_,second,_,last,rfl⟩ nf

example (remaining : ∀ {b a w}, ThreeRoot.Test b a w → F1.Typable (.app (.lam b) a))
    (first : Develop m n) (second : Develop n u) (last : Develop u w) (nf : redexes w = 0) :
    F1.Typable m := ThreeRoot.typable_iff.mpr remaining m ⟨_,_,_,first,second,last,nf⟩

end ThreeClient
