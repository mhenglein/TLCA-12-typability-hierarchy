import FrontierResearch.Lowering.SelfSpec

namespace FrontierResearch.Lowering.SelfFixed
open Problem5 Problem5.Omega Subject SingleRedex FixedOperator
open CriticalDemands (context)
open FreeHeadLowering (bottom)
open NormalHead (Develop)
open BatchSpec (Active Returns Ready Once Limits unary fixed flexible mixed Serves)
open Batch (Offers)
open NestSpec (Pair Iterates iterate)
open NestDepth (Neutral)
open SubjectPreservation (typing_weaken_head)

private theorem kb : F1.HasKind d bottom .star := .all (.var rfl)

private abbrev op (r : Ty) :=
  Ty.all .star (.all .star (.arr (.arr (.var 1) (.var 0)) r))

private abbrev plug (r a t : Ty) :=
  instantiate (r.subst (liftSub (fun | 0 => a | n+1 => .var n))) t

private theorem call (fn : F1.HasType [] g f (op r)) (arg : F1.HasType [] g z (.arr a t)) :
    F1.HasType [] g (.app f z) (plug r a t) := by
  cases F1.Boundary.typing_is_proper arg with
  | arr ka kt =>
    have outer := F1.HasType.inst (.inst fn ka) kt
    change F1.HasType [] g f (.arr (.arr (instantiate (a.rename Nat.succ) t) t) (plug r a t)) at outer
    have drop : instantiate (a.rename Nat.succ) t = a := by
      unfold instantiate
      rw [ConversionCore.tySR]
      exact ConversionCore.tyIdentity a
    rw [drop] at outer
    exact .app outer arg

private theorem other (hit : Active (.lam b)) (out : BatchBody.Out 0 b r)
    (no : ¬ Once 0 b) : r = bottom ∨ ∃ t, r = .arr bottom t := by
  by_cases lam : ∃ c, b = .lam c
  · obtain ⟨c,eq⟩ := lam
    obtain ⟨t,h,_⟩ := out.2 c eq
    exact .inr ⟨t,h⟩
  · exact .inl (out.1 ⟨fun c eq => lam ⟨c,eq⟩,by rintro rfl; exact hit rfl,no⟩)

/-- Start with A = B = ⊥. At each step take the current arrow's
endpoints for A and B. If the body is x a, its output B stays ⊥. -/
private theorem repeats (hit : Active (.lam b)) (out : BatchBody.Out 0 b r)
    (force : Once 0 b → r = .var 0) : SelfSpec.Repeats (op r) := by
  intro g f fn k
  refine iterate (fun z => ∃ a t, F1.HasType [] g z (.arr a t) ∧ (Once 0 b → t = bottom))
    ⟨.arr bottom bottom,plug r bottom bottom,.inst (.inst fn kb) kb,?_⟩ ?_ k
  · intro once
    rw [force once]
    rfl
  rintro z ⟨a,t,hz,flat⟩
  have val := call fn hz
  refine ⟨?_,_,val⟩
  by_cases once : Once 0 b
  · rw [force once,flat once] at val
    exact ⟨bottom,bottom,.inst val (.arr kb kb),fun _ => rfl⟩
  rcases other hit out once with rfl | ⟨s,rfl⟩
  · exact ⟨bottom,bottom,.inst val (.arr kb kb),fun _ => rfl⟩
  · exact ⟨bottom,_,val,fun yes => (once yes).elim⟩

theorem solve (nf : redexes b = 0) (hit : Active (.lam b)) (rv : Returns v)
    (av : Active v) (sv : Ready b v) : SelfSpec.Solved b := by
  let n := freeWidth (.lam b)
  have width : freeWidth b ≤ n+1 := by simp only [n,freeWidth]; omega
  have lim := BatchShape.limits nf sv
  obtain ⟨r,h,out,force⟩ := BatchBody.generalized_fixed rv av nf width lim
  let p := op r
  refine ⟨p,h,repeats hit out force,?_,?_⟩
  · intro z j m _ off f fn
    obtain ⟨_,arg⟩ := off.mono
    exact ⟨_,call fn (typing_weaken_head arg p)⟩
  · intro z u j m pair neutral off f fn k
    by_cases once : Once 0 b
    · have ne : Neutral b := by
        obtain ⟨a,rfl⟩ := once
        intro c eq
        contradiction
      have initial := off.call (NestNeutral.no_return hit once pair (neutral ne))
      refine iterate (fun q => F1.HasType [] (p :: context j) q (.arr bottom bottom))
        (typing_weaken_head initial p) ?_ k
      intro q hq
      have val := call fn hq
      rw [force once] at val
      exact ⟨.inst val (.arr kb kb),_,val⟩
    · obtain ⟨a,arg⟩ := off.mono
      refine iterate (fun q => ∃ t, F1.HasType [] (p :: context j) q (.arr bottom t))
        ⟨a,typing_weaken_head arg p⟩ ?_ k
      rintro q ⟨t,hq⟩
      have val := call fn hq
      refine ⟨?_,_,val⟩
      rcases other hit out once with rfl | ⟨s,rfl⟩
      · exact ⟨bottom,.inst val (.arr kb kb)⟩
      · exact ⟨_,val⟩

end FrontierResearch.Lowering.SelfFixed
