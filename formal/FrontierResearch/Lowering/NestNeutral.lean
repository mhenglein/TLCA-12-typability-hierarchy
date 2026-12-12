import FrontierResearch.Lowering.NestLink

namespace FrontierResearch.Lowering.NestNeutral
open Problem5 Problem5.Omega Subject SingleRedex FixedOperator
open CriticalDemands (context)
open FreeHeadLowering (bottom)
open NormalHead (Develop)
open BatchSpec (Active Returns Once Limits unary fixed flexible mixed)
open Batch (Offers)
open UniformArrowOperand (calls)
open CriticalPositiveCall (declaration)
open NestSpec

open NestLink BatchBody SubjectPreservation

/-- The inner output is neutral. Only inputs really producing that
kind of output may influence the common declaration. -/
private def Eligible (b v : Term) :=
  ∃ u, Pair b v u ∧ (∀ c, u ≠ .lam c)

private def Handles (b : Term) :=
  ∃ p, F1.HasType [] (context (freeWidth (.lam b))) (.lam b) p ∧
    ∀ {v n m}, Eligible b v → Offers n m v → Iterates n p m

private theorem ready (h : Eligible b v) : BatchSpec.Ready b v := by
  obtain ⟨_,pair,_⟩ := h
  exact pair.first

private theorem ordinary (nf : redexes b = 0)
    (nr : ∀ v, Eligible b v → ¬ Returns v) : Handles b := by
  by_cases any : ∃ v, Eligible b v
  · obtain ⟨v,⟨u,pair,neutral⟩,all⟩ := Batch.common _ any nr
    let n := freeWidth (.lam b)
    let k := max n (freeWidth v)
    have width : freeWidth b ≤ k+1 := by simp only [k,n,freeWidth]; omega
    obtain ⟨hv,go⟩ := CriticalPositiveCall.uniform nf pair.normal (Nat.le_max_right n _) width
    obtain ⟨t,hb,res⟩ := go u (CriticalPositiveCall.of_develop pair.inner) pair.outer.1
    rw [res neutral] at hb
    have kp := F1.Boundary.typing_is_proper hv
    have trim := take_context (F1.HasType.lam kp hb) (n := n) (Nat.le_refl _)
    refine ⟨.arr (declaration v) bottom,?_,?_⟩
    · simpa [context,n,List.take_replicate,Nat.min_eq_left (Nat.le_max_left _ _)] using trim
    · intro a j m h offered f fn k
      refine iterate (fun z => F1.HasType [] (.arr (declaration v) bottom :: context j)
        z (declaration v)) (typing_weaken_head (all a j m h offered) _) ?_ k
      intro z hz
      exact ⟨.inst (.app fn hz) kp,_,.app fn hz⟩
  · refine ⟨_,CriticalPositiveCall.declaration_type (u := .lam b) nf (Nat.le_refl _),?_⟩
    intro v n m e
    exact (any ⟨v,e⟩).elim

/-- A direct call of a returning input must itself return a lambda. -/
private theorem plain (act : Active (.lam b)) (e : Eligible b v)
    (ret : Returns v) : Plain 0 b := by
  obtain ⟨u,pair,neutral⟩ := e
  have dev := pair.inner
  have normal := pair.outer.1
  refine ⟨?_,?_,?_⟩
  · rintro c rfl
    cases dev with | lam => exact neutral _ rfl
  · rintro rfl
    exact act rfl
  · rintro ⟨a,rfl⟩
    obtain ⟨c,rfl⟩ : ∃ c, v = .lam (.lam c) := by
      cases v with
      | var | app => contradiction
      | lam z => cases z with
        | var | app => contradiction
        | lam t => exact ⟨_,rfl⟩
    change Develop (.app (.lam (.lam c)) (inst a (.lam (.lam c)))) u at dev
    cases dev with
    | @app _ _ _ A l _ =>
      cases l with
      | @lam _ C _ =>
        change 1 + redexes (.lam C) + redexes A = 0 at normal
        omega
    | beta l _ _ =>
      cases l
      exact neutral _ rfl

theorem no_return (act : Active (.lam b)) (once : Once 0 b)
    (pair : Pair b v u) (neutral : ∀ c, u ≠ .lam c) : ¬ Returns v :=
  fun ret => (plain act ⟨u,pair,neutral⟩ ret).2.2 once

private theorem choose (nf : redexes b = 0) (act : Active (.lam b)) : Handles b := by
  have width : freeWidth b ≤ freeWidth (.lam b)+1 := by simp only [freeWidth]; omega
  by_cases ret : ∃ v, Eligible b v ∧ Returns v
  · obtain ⟨v,ev,rv⟩ := ret
    have plainB := plain act ev rv
    have one := BatchShape.limits nf (ready ev)
    by_cases both : ∃ u, Eligible b u ∧ Active u ∧ Returns u
    · obtain ⟨u,eu,au,ru⟩ := both
      obtain ⟨r,h,out⟩ := precise_fixed ru au nf width (BatchShape.limits nf (ready eu))
      refine ⟨_,h,?_⟩
      intro _ _ _ _ offers
      obtain ⟨_,arg⟩ := offers.mono
      exact fixed_all arg (.inl (out.1 plainB))
    by_cases active : ∃ u, Eligible b u ∧ Active u
    · obtain ⟨u,eu,au⟩ := active
      obtain ⟨r,h,out⟩ := precise_mixed rv au nf width one (BatchShape.limits nf (ready eu))
      refine ⟨_,h,?_⟩
      intro a _ _ ea offers
      refine mixed_all ?_ (.inl (out.1 plainB))
      by_cases hit : Active a
      · exact .inl (offers.call (fun ra => both ⟨a,ea,hit,ra⟩))
      · exact .inr (offers.family hit)
    · obtain ⟨r,h,out⟩ := precise_flexible rv nf width one
      refine ⟨_,h,?_⟩
      intro a _ _ ea offers
      obtain ⟨_,arg⟩ := offers.family (fun hit => active ⟨a,ea,hit⟩)
      exact flexible_all arg (.inl (out.1 plainB))
  · exact ordinary nf (fun v e r => ret ⟨v,e,r⟩)

theorem solve (nf : redexes b = 0) (act : Active (.lam b)) :
    ∃ p, (∀ n, freeWidth (.lam b) ≤ n → F1.HasType [] (context n) (.lam b) p) ∧
      ∀ {v u n m}, Pair b v u → (∀ c, u ≠ .lam c) → Offers n m v → Iterates n p m := by
  obtain ⟨p,supply,go⟩ := choose nf act
  exact ⟨p,fun _ le => FreeOperand.grow supply le,fun h ne => go ⟨_,h,ne⟩⟩

end FrontierResearch.Lowering.NestNeutral
