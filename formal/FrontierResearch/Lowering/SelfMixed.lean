import FrontierResearch.Lowering.SelfChoice

/-! An eligible active operator excludes lambda arguments and bare x.
A separate returning image excludes a second argument anywhere. Together
they allow the two-index chain construction. -/
namespace FrontierResearch.Lowering.SelfMixed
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


open SelfSpec (Solved)
open SelfChoice (mono)

theorem solve (nf : redexes b = 0) (hit : Active (.lam b))
    (self : Ready b (.lam b)) (rv : Returns v) (sv : Ready b v)
    (split : MixLambda.Split b) : Solved b := by
  have ne : Neutral b := by
    rintro c rfl
    exact split _ self trivial hit
  have width : freeWidth b ≤ freeWidth (.lam b) + 1 := by simp only [freeWidth]; omega
  obtain ⟨r,h,out⟩ := SelfChoice.supply nf hit ne rv (BatchShape.limits nf sv)
    (BatchShape.limits nf self) width
  refine ⟨_,h,SelfChoice.self out,?_,?_⟩
  · intro z n m ready off f fn
    by_cases act : Active z
    · exact mono out (off.call (fun ret => split _ ready ret act)) fn 0
    · obtain ⟨_,arg⟩ := off.family act
      exact SelfChoice.family arg fn
  · intro z u n m pair safe off f fn
    by_cases once : Once 0 b
    · exact mono out (off.call (NestNeutral.no_return hit once pair (safe ne))) fn
    by_cases active : Active z
    · exact mono out (off.call (fun ret => split _ pair.first ret active)) fn
    · obtain ⟨_,arg⟩ := off.family active
      exact SelfChoice.plain out once arg fn

end FrontierResearch.Lowering.SelfMixed
