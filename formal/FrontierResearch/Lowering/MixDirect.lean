import FrontierResearch.Lowering.MixPassive

/-! A direct call can be repeated only if its inner result is neutral.
Thus an input starting with two lambdas is a single-call obligation.
In the repeated part, ordinary arrows or the flexible rule suffice. -/
namespace FrontierResearch.Lowering.MixDirect
open Problem5 Problem5.Omega Subject SingleRedex FixedOperator
open CriticalDemands (context)
open FreeHeadLowering (bottom)
open NormalHead (Develop)
open BatchSpec (Active Returns Ready Once Limits unary fixed flexible mixed Serves)
open Batch (Offers)
open UniformArrowOperand (calls)
open NestSpec (Pair Iterates iterate endomorphism)
open NestPath (Ends)
open NestDepth (Neutral Uniform)
open SubjectPreservation (typing_weaken_head)

private theorem kb : F1.HasKind d bottom .star := .all (.var rfl)

open MixLambda (Solved Rich Split serve)

private theorem fixed_step (h : F1.HasType [] (context n) m (.arr bottom bottom)) :
    Iterates n (.all .star (.arr fixed (.var 0))) m := by
  intro f fn k
  refine iterate (fun z => F1.HasType []
    (.all .star (.arr fixed (.var 0)) :: context n) z (.arr bottom bottom))
    (typing_weaken_head h _) ?_ k
  intro z hz
  have next : F1.HasType [] _ (.app f z) bottom := BatchInput.call_fixed fn hz
  exact ⟨.inst next (.arr kb kb),_,next⟩

theorem solve (nf : redexes b = 0) (hit : Active (.lam b)) (once : Once 0 b)
    (rich : Rich b) : Solved b := by
  let n := freeWidth (.lam b)
  have width : freeWidth b ≤ n+1 := by simp only [n,freeWidth]; omega
  have ne : Neutral b := by obtain ⟨a,rfl⟩ := once; intro c eq; contradiction
  by_cases both : ∃ z, Ready b z ∧ Returns z ∧ Active z
  · obtain ⟨z,sz,rz,az⟩ := both
    have h := MixResults.fixed_direct rz az nf width (BatchShape.limits nf sz) once
    refine ⟨_,h,?_,?_⟩
    · intro _ _ _ _ off
      obtain ⟨_,arg⟩ := off.mono
      exact BatchInput.from_fixed arg
    · intro v u _ _ pr neu off
      exact fixed_step (off.call (NestNeutral.no_return hit once pr (neu ne)))
  have split : Split b := fun z sz rz az => both ⟨z,sz,rz,az⟩
  by_cases ret : ∃ v, Ready b v ∧ Returns v
  · obtain ⟨v,sv,rv⟩ := ret
    have one := BatchShape.limits nf sv
    by_cases active : ∃ u, Ready b u ∧ Active u
    · obtain ⟨u,su,au⟩ := active
      obtain ⟨t,h⟩ := MixResults.mixed_direct rv au nf width one (BatchShape.limits nf su) once
      refine ⟨_,h,fun hv off => serve split hv off,?_⟩
      intro z w _ _ pr neu off
      exact MixResults.mono_all (off.call (NestNeutral.no_return hit once pr (neu ne))) (.inl ⟨t,rfl⟩)
    · exact MixPassive.direct nf hit once rv one (fun z sz a => active ⟨z,sz,a⟩)
  · have nr : ∀ z, Ready b z → ¬ Returns z := fun z sz r => ret ⟨z,sz,r⟩
    obtain ⟨z,sz,hz⟩ := rich
    have h := NestFlat.direct_operator (hz.resolve_right (nr z sz))
      (BatchShape.limits nf sz) once nf width
    refine ⟨_,h,?_,?_⟩
    · intro w _ _ sw off f fn
      exact ⟨_,.app fn (typing_weaken_head (off.call (nr w sw)) _)⟩
    · intro w _ j m pr _ off f fn k
      let p := Ty.arr (.arr bottom bottom) bottom
      refine iterate (fun a => F1.HasType [] (p :: context j) a (.arr bottom bottom))
        (typing_weaken_head (off.call (nr w pr.first)) _) ?_ k
      intro a ha
      exact ⟨.inst (.app fn ha) (.arr kb kb),_,.app fn ha⟩

end FrontierResearch.Lowering.MixDirect
