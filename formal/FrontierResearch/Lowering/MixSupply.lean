import FrontierResearch.Lowering.NestDepth

/-! Keep a type on the original input, even when it takes two parallel
developments to see its final shape. Use the extra typing only when
the normal image is passive, non-returning and distinct from I. -/
namespace FrontierResearch.Lowering.MixSupply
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

abbrev independent := Ty.all .star (.all .star (.arr (.var 1) (.var 0)))

def Provides (n : Nat) (m v : Term) :=
  Offers n m v ∧ (¬ Returns v → ¬ Active v → v ≠ Term.identity →
    F1.HasType [] (context n) m independent)

theorem supplies (nf : redexes b = 0) (act : Active (.lam b))
    (first : Develop m V) (step : Develop V v) (nv : redexes v = 0)
    (last : Develop (inst b V) w) (nw : redexes w = 0) (sz : freeWidth m ≤ n) :
    Provides n m v := by
  refine ⟨BatchFull.supplies nf act first step nv last nw sz,?_⟩
  intro nr pa other
  cases v with
  | var | app =>
    obtain ⟨p,typed,fit⟩ := RoundPair.at_input first step nv sz
    have eq : p = bottom := fit.1
    subst p
    exact .inst typed (.all (.all (.arr (.var rfl) (.var rfl))))
  | lam c =>
    obtain ⟨a,rfl⟩ := BatchVisible.visible nf act step nv last nw ⟨c,rfl⟩
    cases step with
    | lam body =>
      exact RoundPair.independent_input first body nv
        (Bool.eq_false_iff.mpr (fun yes => pa ((BatchVisible.active_test (b := c) nv).mpr yes)))
        (by rintro a rfl; exact nr trivial) (by rintro rfl; exact other rfl) sz

/-- One declaration for two different obligations. The condition on
neutral results is necessary only for bodies with no leading binder. -/
def Joint (b : Term) :=
  ∃ p, F1.HasType [] (context (freeWidth (.lam b))) (.lam b) p ∧
    (∀ {v n m}, Ready b v → Provides n m v → Serves n p m) ∧
    (∀ {v u n m}, Pair b v u → (Neutral b → Neutral u) → Provides n m v → Iterates n p m)

private theorem single (nf : redexes b = 0) (act : Active (.lam b))
    (used : 0 < occurrences 0 b) (ok : Ends b 1 m) (sz : freeWidth m ≤ n) :
    ∃ v, Ready b v ∧ Provides n m v := by
  obtain ⟨V,w,first,last,nw⟩ := ok
  change Develop (inst b V) w at last
  obtain ⟨v,next,nv,same⟩ := BatchAdvance.recover used last nw
  exact ⟨v,⟨nv,w,same,nw⟩,supplies nf act first next nv last nw sz⟩

private theorem double (nf : redexes b = 0) (act : Active (.lam b))
    (used : 0 < occurrences 0 b) (ok : Ends b (j+2) m) (sz : freeWidth m ≤ n) :
    ∃ v u, Pair b v u ∧ Provides n m v ∧ (Neutral b → Neutral u) := by
  obtain ⟨V,w,first,last,nw⟩ := NestPath.ready used (by omega) ok
  obtain ⟨u,inner,nu,outer⟩ := BatchAdvance.recover used last nw
  obtain ⟨v,next,nv,same⟩ := BatchAdvance.recover used inner nu
  refine ⟨v,u,⟨nv,same,nu,w,outer,nw⟩,supplies nf act first next nv inner nu sz,?_⟩
  intro ne a eq
  obtain ⟨c,early⟩ := BatchVisible.visible nf act inner nu last nw ⟨a,eq⟩
  cases b with
  | lam => exact ne _ rfl
  | app => contradiction
  | var i =>
    cases i with
    | zero => exact act rfl
    | succ => contradiction

theorem fixed_client (nf : redexes b = 0) (act : Active (.lam b))
    (used : 0 < occurrences 0 b)
    (h : F1.HasType [] (context (freeWidth (.lam b))) (.lam b) p)
    (one : ∀ {v n m}, Ready b v → Provides n m v → Serves n p m)
    (many : ∀ {v u n m}, Pair b v u → (Neutral b → Neutral u) → Provides n m v → Iterates n p m)
    (xs : List (Nat × Term)) (n : Nat) (sz : freeWidth (.lam b) ≤ n+1)
    (ok : ∀ a ∈ xs, 0 < a.1 ∧ Ends b a.1 a.2 ∧ freeWidth a.2 ≤ n+1) :
    F1.HasType [] (p :: context (n+1)) (NestPath.body xs) bottom := by
  have src := FreeOperand.grow h sz
  have kp := F1.Boundary.typing_is_proper src
  have fn : F1.HasType [] (p :: context (n+1)) (.var 0) p := .var rfl kp
  induction xs with
  | nil => exact .var rfl kb
  | cons a xs ih =>
    obtain ⟨k,m⟩ := a
    obtain ⟨pos,pass,width⟩ := ok (k,m) (by simp)
    have prev := ih (fun a h => ok a (by simp [h]))
    have arg : ∃ s, F1.HasType [] (p :: context (n+1))
        (NestSpec.chain (.var 0) k (rename Nat.succ m)) s := by
      match k with
      | 0 => exact (Nat.lt_irrefl _ pos).elim
      | 1 =>
        obtain ⟨v,hv,off⟩ := single nf act used pass width
        exact one hv off fn
      | j+2 =>
        obtain ⟨v,u,pair,off,ne⟩ := double nf act used pass width
        exact many pair ne off fn (j+1)
    obtain ⟨_,typed⟩ := arg
    exact .app (.inst prev (.arr (F1.Boundary.typing_is_proper typed) kb)) typed

theorem uniform (nf : redexes b = 0) (act : Active (.lam b))
    (used : 0 < occurrences 0 b) (joint : Joint b) : Uniform b (Ends b) := by
  obtain ⟨p,h,one,many⟩ := joint
  refine ⟨p,?_⟩
  intro xs n sz ok
  have src := FreeOperand.grow h sz
  have kp := F1.Boundary.typing_is_proper src
  have client := fixed_client nf act used h one many xs n sz ok
  exact ⟨src,client,.app (.lam kp client) src,fun ne => NestPath.three used ne
    (fun a ha => ⟨(ok a ha).1,(ok a ha).2.1⟩)⟩

end FrontierResearch.Lowering.MixSupply
