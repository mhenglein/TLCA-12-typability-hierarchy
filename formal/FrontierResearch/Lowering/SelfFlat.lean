import FrontierResearch.Lowering.SelfSpec

namespace FrontierResearch.Lowering.SelfFlat

open Problem5 Problem5.Omega Subject SingleRedex FixedOperator
open CriticalDemands (context)
open FreeHeadLowering (bottom)
open NormalHead (Develop)
open BatchSpec (Active Returns Ready Limits)
open Batch (Offers)
open NestSpec (Pair Iterates iterate)
open NestDepth (Neutral)
open SubjectPreservation (typing_weaken_head)

private theorem kb : F1.HasKind d bottom .star := .all (.var rfl)

private abbrev arrow := Ty.arr bottom bottom
private abbrev poly := Ty.all .star (.arr (.arr (.var 0) bottom) bottom)

/-- Give the inner copy type (⊥ → ⊥) → ⊥. The outer copy can
accept this type and each subsequent result at the same instance. -/
private theorem accepts_self : SelfSpec.Repeats poly := by
  intro g f fn k
  have ka : F1.HasKind [] arrow .star := .arr kb kb
  have outer := F1.HasType.inst fn ka
  refine iterate (fun z => F1.HasType [] g z (.arr arrow bottom)) (.inst fn kb) ?_ k
  intro z hz
  have r : F1.HasType [] g (.app f z) bottom := .app outer hz
  exact ⟨.inst r (.arr ka kb),_,r⟩

private theorem external_nested (nr : ∀ v, Ready b v → ¬ Returns v)
    (hv : Ready b v) (off : Offers n m v) :
    Iterates n poly m := by
  intro f fn k
  refine iterate (fun z => F1.HasType [] (poly :: context n) z arrow)
    (typing_weaken_head (off.call (nr v hv)) _) ?_ k
  intro z hz
  have head : F1.HasType [] (poly :: context n) f (Ty.arr arrow bottom) :=
    .inst fn kb
  have out : F1.HasType [] (poly :: context n) (.app f z) bottom :=
    .app head hz
  have next : F1.HasType [] (poly :: context n) (.app f z) arrow :=
    .inst out (show F1.HasKind [] arrow .star from .arr kb kb)
  exact ⟨next, ⟨bottom,out⟩⟩

theorem solve (nf : redexes b = 0) (hit : Active (.lam b))
    (self : Ready b (.lam b))
    (nr : ∀ v, Ready b v → ¬ Returns v) : SelfSpec.Solved b := by
  have nonlam : ∀ c, b ≠ .lam c := by
    intro c eq
    subst b
    exact (nr _ self) trivial
  have xne : b ≠ .var 0 := by
    rintro rfl
    exact hit rfl
  have lim : Limits (.lam b) 0 b := BatchShape.limits nf self
  have op := NestFlat.universal_operator hit lim nonlam xne nf _ (Nat.le_refl _)
  refine ⟨poly,op,accepts_self,?_,?_⟩
  · intro v n m hv off f fn
    exact external_nested nr hv off fn 0
  · intro v u n m pair _ off
    exact external_nested nr pair.first off

end FrontierResearch.Lowering.SelfFlat
