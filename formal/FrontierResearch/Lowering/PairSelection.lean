import FrontierResearch.Lowering.SelfTyping

/-! Choose one declaration for all normal images, also supporting the
shared self-call whenever the operator itself passes the first test. -/
namespace FrontierResearch.Lowering.PairSelection
open Problem5 Problem5.Omega Subject SingleRedex FixedOperator NormalHead
open CriticalDemands (context)
open FreeHeadLowering (bottom)
open BatchSpec (Active Ready Once Serves)
open NestSpec (Pair Iterates chain iterate)
open NestDepth (Neutral Finishes)
open SelfClient (Eligible)
open MixSupply (Provides Joint)
open UniformArrowOperand (calls)
open CriticalPositiveCall (declaration)

/-- The two-call test forces an intermediate result to stay neutral
whenever the normal body is active and neutral. -/
theorem pair (nf : redexes b = 0) (hit : Active (.lam b))
    (used : 0 < occurrences 0 b) (nv : redexes v = 0)
    (test : Finishes b v 2) : ∃ u, Pair b v u ∧ (Neutral b → Neutral u) := by
  obtain ⟨w,d,nw⟩ := test
  obtain ⟨u,l,nu,r⟩ := BatchAdvance.recover (v := inst b v) used d nw
  refine ⟨u,⟨nv,l,nu,w,r,nw⟩,?_⟩
  intro ne a eq
  obtain ⟨c,h⟩ := BatchVisible.visible nf hit l nu d nw ⟨a,eq⟩
  cases b with
  | lam => exact ne _ rfl
  | app => contradiction
  | var i => cases i with
    | zero => exact hit rfl
    | succ => contradiction

private theorem joint (sol : MixLambda.Solved b) : Joint b := by
  obtain ⟨p,h,one,many⟩ := sol
  exact ⟨p,h,fun hv off => one hv off.1,fun pr ne off => many pr ne off.1⟩

/-- Reuse the earlier case split with the raw supply left abstract. -/
private theorem external (nf : redexes b = 0) (used : 0 < occurrences 0 b)
    (hit : Active (.lam b)) : Joint b := by
  by_cases shape : Once 0 b ∨ ∃ c, b = .lam c
  · by_cases rich : MixLambda.Rich b
    · rcases shape with once|⟨c,rfl⟩
      · exact joint (MixDirect.solve nf hit once rich)
      · exact joint (MixLambda.solve nf hit rich)
    have quiet : MixIdentity.Quiet b := fun v r =>
      ⟨fun a => rich ⟨v,r,.inl a⟩,fun a => rich ⟨v,r,.inr a⟩⟩
    by_cases any : ∃ v u, Pair b v u
    case neg => exact joint (MixLambda.no_pair nf any)
    obtain ⟨v,u,pr⟩ := any
    rcases shape with once|⟨c,rfl⟩
    · exact MixIdentity.direct nf once quiet
    · exact MixIdentity.delayed nf hit quiet pr
  have ne : Neutral b := fun c eq => shape (.inr ⟨c,eq⟩)
  have easy : NestDepth.Simple b := by
    cases b with
    | var => exact .inl rfl
    | lam => exact (ne _ rfl).elim
    | app f a => exact .inr ⟨f,a,rfl,fun eq => shape (.inl ⟨a,by rw [eq]⟩)⟩
  obtain ⟨p,h,applyAll⟩ := NestNeutral.solve nf hit
  refine ⟨p,h _ (Nat.le_refl _),?_,fun pr safe off => applyAll pr (safe ne) off.1⟩
  intro v n m ready off f fn
  obtain ⟨u,pr,safe⟩ := pair nf hit used ready.1 (NestDepth.one_all nf easy ready.2 1)
  exact applyAll pr (safe ne) off.1 fn 0

def Uniform (b : Term) (p : Ty) :=
  F1.HasType [] (context (freeWidth (.lam b))) (.lam b) p ∧
    (Eligible b → SelfSpec.Repeats p) ∧
    ∀ {v n m k}, redexes v = 0 → Finishes b v (k+1) → Provides n m v →
      ∀ {f}, F1.HasType [] (p :: context n) f p → ∃ t,
        F1.HasType [] (p :: context n) (chain f (k+1) (rename Nat.succ m)) t

private theorem quiet (nf : redexes b = 0) (no : ¬ Active (.lam b)) :
    ∃ p, Uniform b p := by
  let p := declaration (.lam b)
  have go {g f z a} (fn : F1.HasType [] g f p) (arg : F1.HasType [] g z a) (k : Nat) :
      ∃ t, F1.HasType [] g (chain f (k+1) z) t := by
    refine iterate (fun z => ∃ t, F1.HasType [] g z t) ⟨a,arg⟩ ?_ k
    rintro x ⟨t,val⟩
    have ok : redexes (inst b Term.identity) = 0 := Decidable.byContradiction no
    unfold p at fn
    rw [declaration,if_pos ok] at fn
    have out := F1.HasType.app (.inst fn (F1.Boundary.typing_is_proper val)) val
    exact ⟨⟨_,out⟩,_,out⟩
  refine ⟨p,CriticalPositiveCall.declaration_type nf (Nat.le_refl _),fun _ {_ _} fn => go fn fn,?_⟩
  intro v n m k _ _ off f fn
  obtain ⟨a,h⟩ := off.1.mono
  exact go fn (SubjectPreservation.typing_weaken_head h _) k

private theorem solve (nf : redexes b = 0) (used : 0 < occurrences 0 b)
    (hit : Active (.lam b))
    (h : F1.HasType [] (context (freeWidth (.lam b))) (.lam b) p)
    (rep : Eligible b → SelfSpec.Repeats p)
    (one : ∀ {v n m}, Ready b v → Provides n m v → Serves n p m)
    (many : ∀ {v u n m}, Pair b v u → (Neutral b → Neutral u) → Provides n m v → Iterates n p m) :
    Uniform b p := by
  refine ⟨h,rep,?_⟩
  intro v n m k nv test off f fn
  cases k with
  | zero => exact one ⟨nv,test⟩ off fn
  | succ j =>
    have two : Finishes b v 2 := by
      obtain ⟨w,l,nw⟩ := test
      have e : NestPath.Ends b (j+1+1) v := ⟨v,w,.refl _,l,nw⟩
      obtain ⟨V,z,prep,d,nz⟩ := NestPath.ready used (by omega) e
      rw [NestDepth.still nv prep] at d
      exact ⟨z,d,nz⟩
    obtain ⟨u,pr,safe⟩ := pair nf hit used nv two
    exact many pr safe off fn (j+1)

theorem choose (nf : redexes b = 0) (used : 0 < occurrences 0 b) :
    ∃ p, Uniform b p := by
  by_cases hit : Active (.lam b)
  case neg => exact quiet nf hit
  by_cases self : Eligible b
  · obtain ⟨p,h,rep,one,many⟩ := SelfClient.choose_active nf hit self
    exact ⟨p,solve nf used hit h (fun _ => rep) (fun hv off => one hv off.1)
      (fun pr ne off => many pr ne off.1)⟩
  · obtain ⟨p,h,one,many⟩ := external nf used hit
    exact ⟨p,solve nf used hit h (fun yes => (self yes).elim) one many⟩

end FrontierResearch.Lowering.PairSelection
