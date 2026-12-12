import FrontierResearch.Lowering.MixDirect
import FrontierResearch.Lowering.MixIdentity

/-! One type for any finite list of positive depths. Each entry is
tested only at its own depth. The chosen type can depend on the normal
body b, never on the context size, list, inputs or their witnesses. -/
namespace FrontierResearch.Lowering.Mix
open Problem5 Problem5.Omega Subject SingleRedex FixedOperator
open BatchSpec (Active Once)
open UniformArrowOperand (calls)
open NestSpec (Pair)
open NestDepth (Uniform Simple)
open NestPath (Ends)
open MixLambda (Solved Rich)
open MixSupply (Joint)
open MixIdentity (Quiet)

private theorem joint (s : Solved b) : Joint b := by
  obtain ⟨p,h,one,many⟩ := s
  exact ⟨p,h,fun hv off => one hv off.1,fun pr ne off => many pr ne off.1⟩

private theorem shapes (simple : ¬ Simple b) :
    calls 0 b = true ∧ (Once 0 b ∨ ∃ c, b = .lam c) := by
  have hit : calls 0 b = true := by
    cases e : calls 0 b with
    | false => exact (simple (.inl e)).elim
    | true => rfl
  refine ⟨hit,?_⟩
  cases b with
  | var => contradiction
  | lam c => exact .inr ⟨c,rfl⟩
  | app f a =>
    by_cases eq : f = .var 0
    · exact .inl ⟨a,by rw [eq]⟩
    · exact (simple (.inr ⟨f,a,rfl,eq⟩)).elim

/-- #195. At least one single-call image is active or returning. -/
theorem rich_case (nf : redexes b = 0) (used : 0 < occurrences 0 b)
    (rich : Rich b) : Uniform b (Ends b) := by
  by_cases easy : Simple b
  · exact NestDepth.own_tests nf used easy
  obtain ⟨hit,shape⟩ := shapes easy
  have act := (BatchVisible.active_test nf).mpr hit
  apply MixSupply.uniform nf act used
  rcases shape with once|⟨c,rfl⟩
  · exact joint (MixDirect.solve nf act once rich)
  · exact joint (MixLambda.solve nf act rich)

/-- #196. All single-call images are passive and non-returning. -/
theorem quiet_case (nf : redexes b = 0) (used : 0 < occurrences 0 b)
    (quiet : Quiet b) : Uniform b (Ends b) := by
  by_cases easy : Simple b
  · exact NestDepth.own_tests nf used easy
  obtain ⟨hit,shape⟩ := shapes easy
  have act := (BatchVisible.active_test nf).mpr hit
  apply MixSupply.uniform nf act used
  by_cases pair : ∃ v u, Pair b v u
  case neg => exact joint (MixLambda.no_pair nf pair)
  obtain ⟨v,u,pr⟩ := pair
  rcases shape with once|⟨c,rfl⟩
  · exact MixIdentity.direct nf once quiet
  · exact MixIdentity.delayed nf act quiet pr

/-- #191. No extra condition on any image. The same raw term and
the three-round path are both included in NestDepth.Uniform. -/
theorem own_tests (nf : redexes b = 0) (used : 0 < occurrences 0 b) :
    Uniform b (Ends b) := by
  by_cases rich : Rich b
  · exact rich_case nf used rich
  · exact quiet_case nf used (fun v h =>
      ⟨fun active => rich ⟨v,h,.inl active⟩,fun ret => rich ⟨v,h,.inr ret⟩⟩)

end FrontierResearch.Lowering.Mix
