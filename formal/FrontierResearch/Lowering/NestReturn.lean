import FrontierResearch.Lowering.NestFamily

namespace FrontierResearch.Lowering.NestReturn
open Problem5 Problem5.Omega Subject SingleRedex FixedOperator
open CriticalDemands (context)
open FreeHeadLowering (bottom)
open NormalHead (Develop)
open BatchSpec (Active Returns Once Limits unary fixed flexible mixed)
open Batch (Offers)
open UniformArrowOperand (calls)
open CriticalPositiveCall (declaration)
open NestSpec

open NestFamily NestLink NestUse BatchBody

private theorem pairs (seen : Seen b v) : ∃ a u, Pair b a u := by
  obtain ⟨u,left|right⟩ := seen
  · exact ⟨_,_,left⟩
  · exact ⟨_,_,right⟩

private theorem inner_returns (h : Pair (.lam c) v u) (ret : Returns v)
    (call : Once 1 c) : Returns u := by
  obtain ⟨d,rfl⟩ : ∃ d, v = .lam (.lam d) := by
    cases v with
    | app | var => contradiction
    | lam a => cases a with
      | lam => exact ⟨_,rfl⟩
      | app | var => contradiction
  obtain ⟨a,rfl⟩ := call
  have nf := h.outer.1
  cases h.inner with
  | lam inner =>
    change Develop (.app (.lam (.lam (rename (upRen (upRen Nat.succ)) d)))
      (subst (lift (one (.lam (.lam d)))) a)) _ at inner
    cases inner with
    | @app _ _ _ A l _ =>
      cases l with
      | @lam _ C _ =>
        change 1 + redexes (.lam C) + redexes A = 0 at nf
        omega
    | beta step _ _ =>
      cases step
      trivial

private theorem double (h : Pair (.lam (.lam d)) v u) : Returns u := by
  cases h.inner with
  | lam step =>
    cases step
    trivial

/-- An active parameter y in λx.λy.c persists in every inner output.
With a returning sample and no active returning sample, c can therefore
be neither a lambda nor a direct call of x. -/
private theorem forced (nf : redexes (.lam c) = 0)
    (hit : Active (.lam (.lam c))) (rv : Returns v) (sv : Seen (.lam c) v)
    (split : ∀ z, Seen (.lam c) z → Returns z → ¬ Active z)
    (use : ¬ calls 0 c = false) : Plain 1 c := by
  have never : ∀ {a u}, Pair (.lam c) a u → ¬ Returns u :=
    fun pair ret => use (passive nf pair (split _ pair.right ret))
  obtain ⟨a,u,h⟩ := pairs sv
  refine ⟨?_,by rintro rfl; exact hit rfl,?_⟩
  · rintro t rfl
    exact never h (double h)
  · intro call
    obtain ⟨z,hz|hz⟩ := sv
    · exact never hz (inner_returns hz rv call)
    · exact never hz rv

private theorem mixed (nf : redexes (.lam c) = 0) (hit : Active (.lam (.lam c)))
    (rv : Returns v) (sv : Seen (.lam c) v)
    (au : Active u) (su : Seen (.lam c) u)
    (split : ∀ z, Seen (.lam c) z → Returns z → ¬ Active z)
    (width : freeWidth c ≤ n+2) :
    ∃ r, F1.HasType [] (context n) (.lam (.lam c))
      (.all unary (.all unary (.arr BatchSpec.mixed r))) ∧ Link r := by
  have one := BatchShape.limits nf sv.ready
  have args := BatchShape.limits nf su.ready
  by_cases pass : calls 0 c = false
  · apply mixed_result (c := c) rv au nf hit width one args pass
    intro a eq
    subst c
    obtain ⟨z,h|h⟩ := su
    · exact separate nf h (split _ h.right (double h)) au
    · exact (split u h.right (double h) au).elim
  · have wide : freeWidth (.lam c) ≤ n+1 := by simp only [freeWidth]; omega
    obtain ⟨r,h,out⟩ := precise_mixed rv au nf wide one args
    obtain ⟨t,rfl,force⟩ := out.2 _ rfl
    rw [force (forced nf hit rv sv split pass)] at h
    exact ⟨_,h,.inr (.inl rfl)⟩

/-- Classify both ends of every pair. A single pair member may impose
both restrictions. Otherwise distinct members can impose them separately. -/
theorem solve (nf : redexes (.lam c) = 0) (hit : Active (.lam (.lam c)))
    (someRet : ∃ v, Seen (.lam c) v ∧ Returns v) : Solution (.lam c) := by
  let n := freeWidth (.lam (.lam c))
  have width : freeWidth c ≤ n+2 := by simp only [n,freeWidth]; omega
  obtain ⟨v,sv,rv⟩ := someRet
  by_cases both : ∃ z, Seen (.lam c) z ∧ Returns z ∧ Active z
  · obtain ⟨z,sz,rz,az⟩ := both
    have wide : freeWidth (.lam c) ≤ n+1 := by simp only [n,freeWidth]; omega
    obtain ⟨r,h,out⟩ := precise_fixed rz az nf wide (BatchShape.limits nf sz.ready)
    obtain ⟨t,rfl,_⟩ := out.2 _ rfl
    refine ⟨_,fun _ le => FreeOperand.grow h le,?_⟩
    intro _ _ _ _ _ off
    obtain ⟨a,arg⟩ := off.mono
    exact fixed_all arg (.inr ⟨t,rfl⟩)
  have split : ∀ z, Seen (.lam c) z → Returns z → ¬ Active z :=
    fun z sz rz az => both ⟨z,sz,rz,az⟩
  by_cases active : ∃ u, Seen (.lam c) u ∧ Active u
  · obtain ⟨u,su,au⟩ := active
    obtain ⟨r,h,link⟩ := mixed nf hit rv sv au su split width
    refine ⟨_,fun _ le => FreeOperand.grow h le,?_⟩
    intro w _ _ _ pair off
    refine mixed_all ?_ link
    by_cases use : Active w
    · exact .inl (off.call (fun r => split _ pair.left r use))
    · exact .inr (off.family use)
  · have none : ∀ z, Seen (.lam c) z → ¬ Active z :=
      fun z sz a => active ⟨z,sz,a⟩
    obtain ⟨a,u,pair⟩ := pairs sv
    have pass := passive nf pair (none _ pair.right)
    obtain ⟨t,h⟩ := flexible_result (c := c) rv nf width (BatchShape.limits nf sv.ready) pass
    refine ⟨_,fun _ le => FreeOperand.grow h le,?_⟩
    intro w _ _ _ pair off
    obtain ⟨_,arg⟩ := off.family (none _ pair.left)
    exact flexible_all arg (.inr ⟨t,rfl⟩)

end FrontierResearch.Lowering.NestReturn
