import FrontierResearch.Lowering.MixReplay
import FrontierResearch.Lowering.NestSufficient

/-! Handle the complementary case in #191. All one-call images are
passive and non-returning. Only the identity image may fail to supply
an arbitrary result type. Its precise role determines the declaration. -/
namespace FrontierResearch.Lowering.MixIdentity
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

open MixSupply (Joint Provides)
open NestIdentity (ident poly offer_id offer_poly)

def Quiet (b : Term) := ∀ v, Ready b v → ¬ Active v ∧ ¬ Returns v

/-- When identity can occur only once, use one specialization for
every single call and a different one for every repeated call. -/
private theorem exception (quiet : Quiet b)
    (op : F1.HasType [] (context (freeWidth (.lam b))) (.lam b) (MixChoice.scheme r))
    (shape : (∃ t, r = .app MixChoice.G t) ∨ ∃ t, r = .arr MixChoice.Y (.app MixChoice.G t))
    (only : ∀ {u}, Pair b Term.identity u → (Neutral b → Neutral u) → False) : Joint b := by
  refine ⟨_,op,?_,?_⟩
  · intro v n m ready off
    obtain ⟨pa,nr⟩ := quiet v ready
    exact MixChoice.single (offer_id off.1 nr pa)
  · intro v u n m pr ne off
    obtain ⟨pa,nr⟩ := quiet v pr.first
    exact MixChoice.repeated (off.2 nr pa (by rintro rfl; exact only pr ne)) shape

private theorem common (op : F1.HasType [] (context (freeWidth (.lam b))) (.lam b) (.arr p q))
    (all : ∀ {v n m}, Ready b v → Offers n m v → F1.HasType [] (context n) m p)
    (next : q = p ∨ q = bottom) : Joint b := by
  refine ⟨_,op,?_,?_⟩
  · intro v n m hv off f fn
    exact ⟨_,.app fn (typing_weaken_head (all hv off.1) _)⟩
  · intro v u n m pr _ off f fn k
    have arg := all pr.first off.1
    refine iterate (fun z => F1.HasType [] (.arr p q :: context n) z p)
      (typing_weaken_head arg _) ?_ k
    intro z h
    refine ⟨?_,_,.app fn h⟩
    rcases next with rfl|rfl
    · exact .app fn h
    · exact .inst (.app fn h) (F1.Boundary.typing_is_proper arg)

/-- A neutral result fixes the output at bottom, independent of the
context size needed by the test witness. -/
private theorem neutral_result (nf : redexes b = 0) (nv : redexes v = 0)
    (dev : Develop (inst b v) u) (nu : redexes u = 0) (ne : Neutral u) :
    F1.HasType [] (context (freeWidth (.lam b))) (.lam b)
      (.arr (CriticalPositiveCall.declaration v) bottom) := by
  let n := freeWidth (.lam b)
  let k := max n (freeWidth v)
  have wide : freeWidth b ≤ k+1 := by simp only [k,n,freeWidth]; omega
  obtain ⟨hv,go⟩ := CriticalPositiveCall.uniform nf nv (Nat.le_max_right n _) wide
  obtain ⟨t,h,res⟩ := go _ (CriticalPositiveCall.of_develop dev) nu
  rw [res ne] at h
  have trim := take_context
    (F1.HasType.lam (F1.Boundary.typing_is_proper hv) h) (n := n) (Nat.le_refl _)
  simpa [context,n,List.take_replicate,Nat.min_eq_left (Nat.le_max_left _ _)] using trim

private abbrev probe := Term.lam (.app (.var 1) (.var 0))

private theorem allowed (b : Term) (i : Nat) : Limits probe i b := by
  induction b generalizing i with
  | var => trivial
  | lam c ih => exact ih _
  | app f a l r =>
    refine ⟨l _,r _,?_,?_⟩
    · intro h; contradiction
    · intro _ h; exact (h rfl).elim

/-- The fixed probe λa.z a accepts every argument. At a direct call
it returns a neutral result and therefore yields the poly → ⊥ type. -/
private theorem unrestricted (nf : redexes b = 0) (once : Once 0 b) :
    F1.HasType [] (context (freeWidth (.lam b))) (.lam b) (.arr poly bottom) := by
  have ready : Ready b probe :=
    NestSufficient.sufficient nf (by rfl) (by decide) (by simp) (allowed b 0)
  obtain ⟨nv,w,dev,nw⟩ := ready
  apply neutral_result nf nv dev nw
  obtain ⟨a,rfl⟩ := once
  change Develop (.app probe (inst a probe)) w at dev
  cases dev with
  | app => intro c h; contradiction
  | beta l r _ =>
    cases l with
    | app => intro c h; contradiction

theorem direct (nf : redexes b = 0) (once : Once 0 b) (quiet : Quiet b) : Joint b := by
  by_cases image : Ready b Term.identity
  · by_cases good : ∃ u, Pair b Term.identity u ∧ Neutral u
    · obtain ⟨u,pr,ne⟩ := good
      have op := neutral_result nf pr.normal pr.inner pr.outer.1 ne
      refine common op ?_ (.inr rfl)
      intro v n m hv off
      exact offer_id off (quiet v hv).2 (quiet v hv).1
    · have size : freeWidth b ≤ freeWidth (.lam b)+1 := by simp only [freeWidth]; omega
      obtain ⟨t,h⟩ := MixReplay.direct nf once image size
      apply exception quiet h (.inl ⟨t,rfl⟩)
      intro u pr ne
      obtain ⟨a,rfl⟩ := once
      exact good ⟨u,pr,ne (by intro z eq; contradiction)⟩
  · refine common (unrestricted nf once) ?_ (.inr rfl)
    intro v n m hv off
    exact offer_poly off (quiet v hv).2 (quiet v hv).1 (by rintro rfl; exact image hv)

theorem delayed (nf : redexes (.lam c) = 0) (act : Active (.lam (.lam c)))
    (quiet : Quiet (.lam c)) (pr : Pair (.lam c) v u) : Joint (.lam c) := by
  have pass := NestUse.passive nf pr (quiet _ pr.outer).1
  have ne : Neutral c := by
    rintro a rfl
    have no := (quiet _ pr.outer).2
    cases pr.inner with
    | lam step => cases step; exact no trivial
  by_cases image : Ready (.lam c) Term.identity
  · by_cases good : ∃ w, Pair (.lam c) Term.identity w
    · obtain ⟨w,pair⟩ := good
      obtain ⟨pa,nr⟩ := quiet w pair.outer
      refine common (NestIdentity.operator pair nr pa (Nat.le_refl _)) ?_ (.inl rfl)
      intro z n m hz off
      exact offer_id off (quiet z hz).2 (quiet z hz).1
    · have size : freeWidth c ≤ freeWidth (.lam (.lam c))+2 := by simp only [freeWidth]; omega
      obtain ⟨t,h⟩ := MixReplay.delayed nf act image pass ne size
      exact exception quiet h (.inr ⟨t,rfl⟩) (fun p _ => good ⟨_,p⟩)
  · have op := NestFlat.passive_poly_operator nf pass ne
      (by rintro rfl; exact act rfl) (by rintro rfl; exact act rfl) _ (Nat.le_refl _)
    refine common op ?_ (.inl rfl)
    intro z n m hz off
    exact offer_poly off (quiet z hz).2 (quiet z hz).1 (by rintro rfl; exact image hz)

end FrontierResearch.Lowering.MixIdentity
