import FrontierResearch.Lowering.NestNeutral

namespace FrontierResearch.Lowering.NestCore
open Problem5 Problem5.Omega Subject SingleRedex FixedOperator
open CriticalDemands (context)
open FreeHeadLowering (bottom)
open NormalHead (Develop)
open BatchSpec (Active Returns Once Limits unary fixed flexible mixed)
open Batch (Offers)
open UniformArrowOperand (calls)
open CriticalPositiveCall (declaration)
open NestSpec

open SubjectPreservation

/-- One preliminary development, then one final development of the
twice substituted body. Neither intermediate has to be normal. -/
def Ready (b m : Term) :=
  ∃ V w, Develop m V ∧ Develop (inst b (inst b V)) w ∧ redexes w = 0

private theorem active_images (nf : redexes b = 0) (used : 0 < occurrences 0 b)
    (act : Active (.lam b)) (ready : Ready b m) (width : freeWidth m ≤ n) :
    ∃ v u, Pair b v u ∧ Offers n m v ∧
      ((∀ c, b ≠ .lam c) → ∀ d, u ≠ .lam d) := by
  obtain ⟨V,w,step,last,nw⟩ := ready
  obtain ⟨u,inner,nu,outer⟩ := BatchAdvance.recover used last nw
  obtain ⟨v,mid,nv,first⟩ := BatchAdvance.recover used inner nu
  refine ⟨v,u,⟨nv,first,nu,w,outer,nw⟩,
    BatchFull.supplies nf act step mid nv inner nu width,?_⟩
  intro notLam d eq
  obtain ⟨_,h⟩ := BatchVisible.visible nf act inner nu last nw ⟨d,eq⟩
  cases b with
  | lam => exact notLam _ rfl
  | app => contradiction
  | var i =>
    cases i with
    | zero => exact act rfl
    | succ => contradiction

private theorem passive (used : 0 < occurrences 0 b) (test : ¬ Active (.lam b))
    (ready : Ready b m) (width : freeWidth m ≤ n) :
    Iterates n (declaration (.lam b)) m := by
  obtain ⟨V,w,step,last,nw⟩ := ready
  obtain ⟨_,inner,nu,_⟩ := BatchAdvance.recover used last nw
  obtain ⟨_,mid,nv,_⟩ := BatchAdvance.recover used inner nu
  obtain ⟨_,arg⟩ := CriticalHead.common_context (RoundPair.typable step mid nv) width
  have ok : redexes (inst b Term.identity) = 0 := Decidable.byContradiction test
  rw [declaration,if_pos ok]
  intro f fn k
  refine iterate (fun v => ∃ t, F1.HasType [] (
      .all .star (.arr (.var 0) (CriticalPositiveCall.result (.var 0) b)) :: context n) v t)
    ⟨_,typing_weaken_head arg _⟩ ?_ k
  rintro v ⟨a,ha⟩
  have res := F1.HasType.app (.inst fn (F1.Boundary.typing_is_proper ha)) ha
  exact ⟨⟨_,res⟩,_,res⟩

/-- Select the declaration before any term, number of variables or depth.
A neutral result comes from the actual double substitution, so an input
which merely passes the single-call test cannot influence that choice. -/
theorem select (nf : redexes b = 0) (used : 0 < occurrences 0 b)
    (lambda : ∀ c, b = .lam c → Active (.lam b) → Solution b) :
    ∃ p, (∀ n, freeWidth (.lam b) ≤ n → F1.HasType [] (context n) (.lam b) p) ∧
      ∀ m n, Ready b m → freeWidth m ≤ n → Iterates n p m := by
  by_cases act : Active (.lam b)
  · by_cases visible : ∃ c, b = .lam c
    · obtain ⟨c,eq⟩ := visible
      obtain ⟨p,supply,all⟩ := lambda c eq act
      refine ⟨p,supply,?_⟩
      intro m n ready width
      obtain ⟨_,_,pair,off,_⟩ := active_images nf used act ready width
      exact all pair off
    · obtain ⟨p,supply,all⟩ := NestNeutral.solve nf act
      refine ⟨p,supply,?_⟩
      intro m n ready width
      obtain ⟨_,_,pair,off,ne⟩ := active_images nf used act ready width
      exact all pair (ne (fun c eq => visible ⟨c,eq⟩)) off
  · exact ⟨declaration (.lam b),fun _ size => CriticalPositiveCall.declaration_type nf size,
      fun _ _ ready size => passive used act ready size⟩

end FrontierResearch.Lowering.NestCore
