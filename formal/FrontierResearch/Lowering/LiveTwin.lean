import FrontierResearch.Lowering.LiveGuard
import FrontierResearch.Lowering.SaturatedCalls

/-! A two-use test of collapse. Both uses are called, and all binders
in the new operator are used whenever that was true of the old one. -/
namespace FrontierResearch.Lowering.LiveTwin
open Problem5 Problem5.Omega Subject SingleRedex FixedOperator
open LiveBound (count)
open LiveCollapse (D Collapse)
open ObserverVariable (K W)
open NonErasingControl (uses nonErasing)
open SaturatedCalls (allApplied)
open SubjectPreservation PolymorphicExpansion
open IdentityOperator (U)

/-- Under r, the rightmost argument is λx.r x. -/
def eta := Term.lam (.app (.var 1) (.var 0))

def body (p : Term) := Term.app
  (.app (.app (.var 0) (rename Nat.succ p)) Term.identity) eta

def test (p : Term) := Term.lam (body p)

private theorem absent (m : Term) (k n : Nat) (far : freeWidth m ≤ k) :
    count k n m = 0 := by
  induction m generalizing n k with
  | var i =>
    have ne : k ≠ i := by simp only [freeWidth] at far; omega
    simp [count,ne]
  | app f u ihf ihu => simp [count,ihf _ _ (Nat.max_le.mp far).1,ihu _ _ (Nat.max_le.mp far).2]
  | lam b ih => exact ih (k+1) 0 (by simp only [freeWidth] at far; omega)

private theorem fresh (m : Term) (r : Nat → Nat) (k : Nat) (miss : ∀ i, r i ≠ k) :
    allApplied k (rename r m) = true := by
  induction m generalizing r k with
  | var i => simp [rename,allApplied,miss]
  | app f u ihf ihu =>
    have l := ihf r k miss
    have v := ihu r k miss
    simp only [rename,allApplied,v]
    generalize rename r f = s at l ⊢
    cases s <;> simp [l]
  | lam b ih =>
    apply ih (upRen r) (k+1)
    rintro (_ | i)
    · simp [upRen]
    · simpa [upRen] using miss i

theorem called (p : Term) : allApplied 0 (body p) = true := by
  simp only [body,allApplied,fresh p Nat.succ 0 (by simp)]
  decide

/-- For closed p the two uses take exactly three and one arguments. -/
theorem shape (sc : freeWidth p = 0) (nf : redexes p = 0) (ne : nonErasing p = true) :
    freeWidth (test p) = 0 ∧ redexes (test p) = 0 ∧ nonErasing (test p) = true ∧
    occurrences 0 (body p) = 2 ∧ count 0 0 (body p) = 3 ∧
    count 0 0 eta = 1 ∧ allApplied 0 (body p) = true := by
  have move : rename Nat.succ p = p := IdentityOperator.ren_same p _ (by intro i hi; omega)
  have no := OneUnusedSplice.no_far_use p 0 (by omega)
  have size := absent p 0 0 (by omega)
  refine ⟨?_,?_,?_,?_,?_,by decide,called p⟩
  all_goals simp only [test,body,move,freeWidth,sc,redexes,nf,nonErasing,ne,uses,occurrences,no,
    count,size,if_true] <;> rfl

private theorem kw : F1.HasKind d W .star :=
  F1.Boundary.typing_is_proper (IdentityOperator.k_first d [])

private theorem kd : F1.HasKind d D .star := .arr kw kw

private theorem old : F1.HasType [] [W] eta W := by
  apply F1.HasType.gen
  apply F1.HasType.gen
  apply F1.HasType.lam (.var rfl)
  have r : F1.HasType [.star,.star] [.var 1,W] (.var 1) W := .var rfl kw
  exact .app (.inst (.inst r (.var (i := 1) rfl)) (.var (i := 0) rfl)) (.var rfl (.var rfl))

private theorem selector :
    F1.HasType [] [W] (.var 0) (.arr D (.arr U D)) :=
  .inst (.inst (.var rfl kw) kd) (F1.Boundary.typing_is_proper (IdentityOperator.id_first [] []))

theorem high (h : HasType [] [] p D) : HasType [] [] (test p) D := by
  have arg := SpliceOmega.typing_rename h Nat.succ (g' := [W]) (by simp)
  exact .lam (F1.Embedding.hasKind_embed kw)
    (.app (.app (.app (F1.Embedding.hasType_embed selector) arg)
      (F1.Embedding.hasType_embed (IdentityOperator.id_first [] [W]))) (F1.Embedding.hasType_embed old))

theorem low (h : F1.HasType [] [] p D) : F1.HasType [] [] (test p) D :=
  .lam kw (.app (.app (.app selector (typing_weaken_head h W))
    (IdentityOperator.id_first [] [W])) old)

private theorem start (p : Term) :
    inst (body p) K =
      .app (.app (.app K p) Term.identity) (.lam (.app K (.var 0))) := by
  change Term.app (.app (.app K (inst (rename Nat.succ p) K)) Term.identity) _ = _
  rw [SpliceOmega.inst_rename]
  rfl

theorem reduce (p : Term) : Steps (.app (test p) K) (.app p K) := by
  apply Steps.cons (.beta _ _)
  rw [start]
  apply Steps.cons (.left (.left (.beta _ _)))
  apply Steps.cons (.left (.beta _ _))
  change Steps (.app (inst (rename Nat.succ p) Term.identity) _) _
  rw [SpliceOmega.inst_rename]
  exact .cons (.right (.lam (.beta _ _))) (.refl _)

private theorem erase : Restores (.app (.app K p) Term.identity) p := by
  intro d g t wf h
  have i := IdentityOperator.id_first d g
  have back : F1.HasType d g (.app (.lam (rename Nat.succ p)) Term.identity) t :=
    .app (.lam (F1.Boundary.typing_is_proper i) (typing_weaken_head h U)) i
  exact Restores.left (show Restores (.app K p) (.lam (rename Nat.succ p)) from
    fun ok v => linear_beta (by decide) v ok) wf back

private theorem expand : Restores (.lam (.app K (.var 0))) K :=
  Restores.lam (show Restores (.app K (.var 0)) (.lam (.var 1)) from
    fun ok v => linear_beta (by decide) v ok)

/-- The reverse direction uses the partial-call theorem at the last
argument. The operator p is arbitrary, even open. -/
theorem first (wf : WellFormed d g) :
    F1.HasType d g (.app (test p) K) t ↔ F1.HasType d g (.app p K) t := by
  constructor
  · exact fun h => typing_steps h wf (reduce p)
  · intro h
    apply (SaturatedCalls.one_argument_iff (vs := []) .kestrel (called p) wf).mpr
    change F1.HasType d g (inst (body p) K) t
    rw [start]
    exact erase.left wf (expand.right wf h)

theorem typable :
    F1.Typable (.app (test p) K) ↔ F1.Typable (.app p K) := by
  constructor <;> rintro ⟨d,g,t,ctx,wf,h⟩ <;> refine ⟨d,g,t,ctx,wf,?_⟩
  · exact (first wf).mp h
  · exact (first wf).mpr h

def Twin (b : Term) := LiveGuard.AtThree b ∧ occurrences 0 b = 2 ∧ allApplied 0 b = true

theorem collapse_iff : Collapse ↔ ∀ b, Twin b → F1.Typable (.app (.lam b) K) := by
  constructor
  · exact fun all b ok => LiveGuard.collapse_iff.mp all b ok.1
  · intro testAll
    apply collapse_iff_applications.mpr
    intro p sc nf ne src
    obtain ⟨_,normal,used,twice,size,_,called⟩ := shape sc nf ne
    exact typable.mp (testAll (body p) ⟨⟨normal,used,size,high src⟩,twice,called⟩)

/-- On the canonical family even exact retyping is equivalent pointwise
to some typing of the original closed program. -/
theorem canonical_iff (sc : freeWidth u = 0) :
    F1.HasType [] [] (test (canonical u)) D ↔ F1.Typable u := by
  constructor
  · intro h
    have a := F1.HasType.app h (IdentityOperator.k_first [] [])
    have p := typing_steps a (by simp [WellFormed]) (reduce (canonical u))
    exact FixedResultReduction.extract_open (n := 0)
      (ProjectionGuard.closedTest_first_reflect ⟨[],[],W,trivial,by simp,p⟩)
  · exact fun h => low ((canonical_first_iff sc).mpr h)

theorem exact_iff : Collapse ↔
    ∀ {u a}, HasType [] [] u a → F1.HasType [] [] (test (canonical u)) D := by
  constructor
  · intro all u a h
    exact low (collapse_iff_canonical.mp all h)
  · intro testAll
    apply collapse_iff_canonical.mpr
    intro u a h
    have sc := Nat.eq_zero_of_le_zero (source_scope h)
    exact (canonical_first_iff sc).mpr ((canonical_iff sc).mp (testAll h))

end FrontierResearch.Lowering.LiveTwin
