import FrontierResearch.Lowering.PairExact
import FrontierResearch.Lowering.MixSupply

namespace FrontierResearch.Lowering.PairOffers

open Problem5 Problem5.Omega Subject SingleRedex FixedOperator
open CriticalDemands (context)
open FreeHeadLowering (bottom)
open UniformArrowOperand (calls)
open BatchSpec (Active Returns)
open Batch (Offers)
open PairType (code canonical)

private theorem kb : F1.HasKind d bottom .star := .all (.var rfl)
private abbrev idTy := Ty.all .star (.arr (.var 0) (.var 0))
private abbrev independent := Ty.all .star (.all .star (.arr (.var 1) (.var 0)))

private theorem independent_id (h : F1.HasType [] (context n) m independent) :
    F1.HasType [] (context n) m idTy := by
  have up := F1Abstraction.type_subst (e := [.star]) (s := Ty.var) h (by simp)
  have ka : F1.HasKind [.star] (.var 0) .star := .var rfl
  have twice := F1.HasType.inst (F1.HasType.inst up ka) ka
  change F1.HasType [.star] _ m ((Ty.var 0).arr (Ty.var 0)) at twice
  apply F1.HasType.gen
  simpa [context, bottom, independent, idTy, Ty.rename, Ty.subst, upRen, liftSub] using twice

private abbrev polymorphic := Ty.all .star (.all .star (.arr (.var 0) (.var 1)))

private theorem swap (h : F1.HasType [] (context n) m polymorphic) :
    F1.HasType [] (context n) m independent := by
  have up := F1Abstraction.type_subst (e := [.star,.star]) (s := Ty.var) h (by simp)
  have kz : F1.HasKind [.star,.star] (.var 0) .star := .var rfl
  have ka : F1.HasKind [.star,.star] (.var 1) .star := .var rfl
  have twice := F1.HasType.inst (F1.HasType.inst up kz) ka
  change F1.HasType [.star,.star] _ m ((Ty.var 1).arr (Ty.var 0)) at twice
  apply F1.HasType.gen
  apply F1.HasType.gen
  simpa [context,bottom,Ty.rename,Ty.subst,upRen,liftSub] using twice

open CriticalPositiveCall (declaration)

/-- For a non-returning image, the only alternative to a fixed arrow
or the identity is the independent result supplied by the stronger proof. -/
private theorem offers (nf : redexes v = 0)
    (extra : ¬ Returns v → ¬ Active v → v ≠ Term.identity →
      F1.HasType [] (context n) m independent)
    (h : F1.HasType [] (context n) m (PairType.canonical v)) : Offers n m v := by
  have neutral (hb : F1.HasType [] (context n) m bottom) (e : declaration v = bottom) :
      Offers n m v :=
    ⟨⟨bottom,.inst hb (.arr kb kb)⟩,fun _ => ⟨.var 0,.inst hb (.all (.arr (.var rfl) (.var rfl)))⟩,
      fun _ => e.symm ▸ hb,fun _ => .inst hb (.arr kb kb),
      fun _ _ => .inst hb (.all (.arr (.var rfl) (.var rfl)))⟩
  cases v with
  | var | app => exact neutral h rfl
  | lam c =>
    have test := BatchVisible.active_test (b := c) nf
    unfold PairType.canonical at h
    rw [code] at h
    split at h
    · next hit =>
      have act := test.mpr hit
      have eq : ¬ Returns (.lam c) → declaration (.lam c) = .arr bottom bottom := by
        intro no
        rw [declaration,if_neg (show redexes (inst c Term.identity) ≠ 0 from act)]
        cases c with
        | lam => exact (no trivial).elim
        | var i => cases i <;> rfl
        | app => rfl
      have base : ¬ Returns (.lam c) → F1.HasType [] (context n) m (.arr bottom bottom) := by
        intro no
        cases c with
        | lam => exact (no trivial).elim
        | var i => cases i <;> exact h
        | app => exact h
      refine ⟨⟨_,h⟩,fun neg => (neg act).elim,?_,base,fun nr ne => (ne (eq nr)).elim⟩
      intro nr
      rw [eq nr]
      exact base nr
    · next miss =>
      have quiet : ¬ Active (.lam c) := fun a => miss (test.mp a)
      have notActive : redexes (inst c Term.identity) = 0 := Decidable.byContradiction quiet
      have id : ¬ Returns (.lam c) → F1.HasType [] (context n) m idTy := by
        intro nr
        by_cases other : Term.lam c = Term.identity
        · obtain rfl : c = .var 0 := Term.lam.inj other
          exact h
        exact independent_id (extra nr quiet other)
      refine ⟨⟨_,.inst h kb⟩,fun _ => ⟨_,h⟩,?_,fun nr => .inst (id nr) kb,fun nr _ => id nr⟩
      intro nr
      rw [declaration,if_pos notActive]
      cases c with
      | lam => exact (nr trivial).elim
      | var i => cases i <;> exact h
      | app => exact h

/-- The stronger result type is essential here. Instantiation acts on
an outer quantifier, not on the codomain of an already built arrow. -/
theorem provides (first : NormalHead.Develop m t) (second : NormalHead.Develop t v)
    (nf : redexes v = 0) (width : freeWidth m ≤ n) : MixSupply.Provides n m v := by
  have h := PairExact.typing first second nf width
  suffices extra : ¬ Returns v → ¬ Active v → v ≠ Term.identity →
      F1.HasType [] (context n) m independent from ⟨offers nf extra h,extra⟩
  intro nr quiet other
  have poly := PairFlexible.typing first second nf width
  cases v with
  | var | app =>
    exact .inst (show F1.HasType [] (context n) m bottom from h)
      (.all (.all (.arr (.var rfl) (.var rfl))))
  | lam c =>
    have miss : ¬ calls 0 c = true := fun yes => quiet ((BatchVisible.active_test (b := c) nf).mpr yes)
    unfold PairResult.scheme PairResult.result at poly
    rw [PairResult.code,if_neg miss] at poly
    apply swap
    cases c with
    | lam => exact (nr trivial).elim
    | var i => cases i with
      | zero => exact (other rfl).elim
      | succ i =>
        simpa [polymorphic,PairResult.code,RoundPairTyping.fresh,RoundPairTyping.extendTypes,
          PairResult.slots,PairResult.raised,bottom,Ty.rename,upRen] using poly
    | app => exact poly

end FrontierResearch.Lowering.PairOffers
