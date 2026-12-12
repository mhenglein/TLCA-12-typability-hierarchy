import FrontierResearch.Lowering.NestDepth
import FrontierResearch.Lowering.MixResults

/-!
Classify single-call images first. Only actual repeated calls need a
reusable result. This distinction matters when a λ binds y before the
direct call of x, or hides that call behind another λ.
-/
namespace FrontierResearch.Lowering.MixLambda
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

open NestLink (fixed_all mixed_all flexible_all)
open NestUse (passive separate)

def Rich (b : Term) := ∃ v, Ready b v ∧ (Active v ∨ Returns v)

def Solved (b : Term) :=
  ∃ p, F1.HasType [] (context (freeWidth (.lam b))) (.lam b) p ∧
    (∀ {v n m}, Ready b v → Offers n m v → Serves n p m) ∧
    (∀ {v u n m}, Pair b v u → (Neutral b → Neutral u) → Offers n m v → Iterates n p m)

theorem no_pair (nf : redexes b = 0) (none : ¬ ∃ v u, Pair b v u) : Solved b := by
  obtain ⟨p,h,serve⟩ := Batch.select nf
  refine ⟨p,h _ (Nat.le_refl _),fun hv off => serve _ _ _ hv off,?_⟩
  intro v u n m pair
  exact (none ⟨v,u,pair⟩).elim

abbrev Split (b : Term) := ∀ v, Ready b v → Returns v → ¬ Active v
private abbrev A := Ty.var 0
private abbrev J := Ty.abs .star A
private abbrev ret (t : Ty) := Ty.all .star (.arr (.app (.var 2) A) t)
abbrev scheme (t : Ty) := Ty.all unary (.all unary (.arr mixed t))
private abbrev Family (g : List Ty) (m : Term) :=
  ∃ a, F1.HasType [] g m (.all .star (.arr A a))

private theorem options (split : Split b) (hv : Ready b v) (off : Offers n m v) :
    F1.HasType [] (context n) m (.arr bottom bottom) ∨ Family (context n) m := by
  by_cases act : Active v
  · exact .inl (off.call (fun r => split _ hv r act))
  · exact .inr (off.family act)

theorem serve (split : Split b) (hv : Ready b v) (off : Offers n m v) :
    Serves n (scheme r) m := BatchInput.from_mixed (options split hv off)

/-- Delayed case. At F = identity the domain is the flexible family.
The result is again a family, independently of its tail. -/
private theorem family_step (fn : F1.HasType [] g f (scheme (ret t)))
    (h : Family g m) : Family g (.app f m) := by
  have head := F1.HasType.inst fn (show F1.HasKind [] J unary from .abs (.var rfl))
  have ka : F1.HasKind [.star,unary] A .star := .var rfl
  have kg : F1.HasKind [.star,unary] (.app (.var 1) A) .star := .app (.var rfl) ka
  have cv : F1.Conv [unary] .star
      (.all .star (.arr (.app J A) (.app J (.app (.var 1) A)))) flexible :=
    .all (.arr (.beta (.var rfl) ka ka) (.beta (.var rfl) kg kg))
  have use {q} (hd : F1.HasType [] g f (.all unary
      (.arr (.all .star (.arr (.app J A) (.app J (.app (.var 1) A))))
        (.all .star (.arr (.app J A) q))))) : Family g (.app f m) := by
    cases F1.Boundary.typing_is_proper hd with
    | all kind =>
      cases kind with
      | arr _ kr =>
        have conv := F1.Conv.all (F1.Conv.arr cv (.refl kr))
        have flex := F1.HasType.conv hd conv (F1.conv_wellKinded conv).2
        obtain ⟨_,hm⟩ := h
        obtain ⟨_,res⟩ := BatchInput.call_flexible flex hm
        have finish {s} (hr : F1.HasType [] g (.app f m) (.all .star (.arr (.app J A) s))) :
            Family g (.app f m) := by
          cases F1.Boundary.typing_is_proper hr with
          | all kind =>
            cases kind with
            | arr _ ks =>
              have k : F1.HasKind [.star] A .star := .var rfl
              exact ⟨s,.conv hr (.all (.arr (.beta (.var rfl) k k) (.refl ks)))
                (.all (.arr k ks))⟩
        exact finish res
  exact use head


private theorem mixed_case (nf : redexes (.lam c) = 0) (hit : Active (.lam (.lam c)))
    (rv : Returns v) (sv : Ready (.lam c) v)
    (au : Active u) (su : Ready (.lam c) u)
    (split : Split (.lam c)) (pair : Pair (.lam c) a d) : Solved (.lam c) := by
  let n := freeWidth (.lam (.lam c))
  have width : freeWidth c ≤ n+2 := by simp only [n,freeWidth]; omega
  have one := BatchShape.limits nf sv
  have args := BatchShape.limits nf su
  have byLink : ∀ r, F1.HasType [] (context n) (.lam (.lam c)) (scheme r) →
      NestLink.Link r → Solved (.lam c) := by
    intro r h link
    refine ⟨_,h,fun hv off => serve split hv off,?_⟩
    intro z _ _ _ pr _ off
    exact mixed_all (options split pr.first off) link
  by_cases pass : calls 0 c = false
  · by_cases active : ∃ z w, Pair (.lam c) z w ∧ Active z
    · obtain ⟨z,w,pr,az⟩ := active
      obtain ⟨r,h,link⟩ := NestFamily.mixed_result (c := c) rv au nf hit width one args pass (by
        rintro s rfl
        exact separate nf pr (split _ pr.outer (NestReturn.double pr)) az)
      exact byLink _ h link
    · obtain ⟨t,h,_⟩ := NestFamily.mixed_family (c := c) rv au nf width one args pass
      refine ⟨_,h,fun hv off => serve split hv off,?_⟩
      intro z w k m pr _ off f fn j
      obtain ⟨q,hq⟩ := off.family (fun ac => active ⟨z,w,pr,ac⟩)
      have start : Family (scheme (ret t) :: context k) (rename Nat.succ m) :=
        ⟨q,typing_weaken_head hq _⟩
      refine iterate (Family _) start ?_ j
      intro l hl
      obtain ⟨s,res⟩ := family_step fn hl
      exact ⟨⟨s,res⟩,_,res⟩
  · have never : ∀ {z w}, Pair (.lam c) z w → ¬ Returns w :=
      fun pr rw => pass (passive nf pr (split _ pr.outer rw))
    have wide : freeWidth (.lam c) ≤ n+1 := by simp only [freeWidth]; omega
    by_cases call : Once 1 c
    · obtain ⟨t,h⟩ := MixResults.mixed_under rv au nf wide one args call
      refine ⟨_,h,fun hv off => serve split hv off,?_⟩
      intro z w k m pr _ off
      exact MixResults.mono_all (off.call (fun rz => never pr
        (NestReturn.inner_returns pr rz call))) (.inr ⟨t,rfl⟩)
    · have plain : BatchBody.Plain 1 c := by
        refine ⟨?_,by rintro rfl; exact hit rfl,call⟩
        rintro s rfl
        exact never pair (NestReturn.double pair)
      obtain ⟨r,h,out⟩ := BatchBody.precise_mixed rv au nf wide one args
      obtain ⟨t,rfl,force⟩ := out.2 _ rfl
      rw [force plain] at h
      exact byLink _ h (.inr (.inl rfl))

theorem solve (nf : redexes (.lam c) = 0) (hit : Active (.lam (.lam c)))
    (rich : Rich (.lam c)) : Solved (.lam c) := by
  by_cases any : ∃ a d, Pair (.lam c) a d
  case neg => exact no_pair nf any
  obtain ⟨a,d,pair⟩ := any
  let n := freeWidth (.lam (.lam c))
  have width : freeWidth c ≤ n+2 := by simp only [n,freeWidth]; omega
  by_cases both : ∃ z, Ready (.lam c) z ∧ Returns z ∧ Active z
  · obtain ⟨z,sz,rz,az⟩ := both
    have wide : freeWidth (.lam c) ≤ n+1 := by simp only [n,freeWidth]; omega
    obtain ⟨r,h,out⟩ := BatchBody.precise_fixed rz az nf wide (BatchShape.limits nf sz)
    obtain ⟨t,rfl,_⟩ := out.2 _ rfl
    refine ⟨_,h,?_,?_⟩
    · intro _ _ _ _ off
      obtain ⟨_,arg⟩ := off.mono
      exact BatchInput.from_fixed arg
    · intro _ _ _ _ _ _ off
      obtain ⟨_,arg⟩ := off.mono
      exact fixed_all arg (.inr ⟨t,rfl⟩)
  have split : Split (.lam c) := fun z sz rz az => both ⟨z,sz,rz,az⟩
  by_cases retv : ∃ v, Ready (.lam c) v ∧ Returns v
  · obtain ⟨v,sv,rv⟩ := retv
    by_cases active : ∃ u, Ready (.lam c) u ∧ Active u
    · obtain ⟨u,su,au⟩ := active
      exact mixed_case nf hit rv sv au su split pair
    have none : ∀ z, Ready (.lam c) z → ¬ Active z := fun z sz a => active ⟨z,sz,a⟩
    have pass := passive nf pair (none _ pair.outer)
    obtain ⟨t,h⟩ := NestFamily.flexible_result (c := c) rv nf width (BatchShape.limits nf sv) pass
    refine ⟨_,h,?_,?_⟩
    · intro z _ _ hz off
      obtain ⟨_,arg⟩ := off.family (none _ hz)
      exact BatchInput.from_flexible arg
    · intro z _ _ _ pr _ off
      obtain ⟨_,arg⟩ := off.family (none _ pr.first)
      exact flexible_all arg (.inr ⟨t,rfl⟩)
  · have nr : ∀ z, Ready (.lam c) z → ¬ Returns z := fun z sz r => retv ⟨z,sz,r⟩
    obtain ⟨z,sz,hz⟩ := rich
    have nonlam : ∀ t, c ≠ .lam t := by
      rintro t rfl
      exact nr _ pair.outer (NestReturn.double pair)
    have h := NestFlat.flat_operator (hz.resolve_right (nr z sz)) (BatchShape.limits nf sz)
      nonlam (by rintro rfl; exact hit rfl) nf n (Nat.le_refl _)
    refine ⟨_,h,?_,?_⟩
    · intro w _ _ sw off f fn
      exact ⟨_,.app fn (typing_weaken_head (off.call (nr w sw)) _)⟩
    · intro w _ _ _ pr _ off
      exact endomorphism (off.call (nr w pr.first))

end FrontierResearch.Lowering.MixLambda
