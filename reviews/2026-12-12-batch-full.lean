import FrontierResearch.Lowering.BatchFull

namespace BatchFullReview
open FrontierResearch FrontierResearch.Problem5 FrontierResearch.Problem5.Omega
open FrontierResearch.Lowering Subject SingleRedex FixedOperator NormalHead
open FreeHeadLowering (bottom)
open CriticalDemands (context)
open BatchFull (Ready)
open Batch (program)

private abbrev x := Term.var 0
private abbrev y := Term.var 1
private abbrev I := Term.identity
private abbrev D := Term.selfApp
private abbrev L := Term.lam (.lam (.app x y))
private abbrev delay (m : Term) := Term.app I m
private abbrev etaBody := Term.app y x
private abbrev V := Term.lam (delay etaBody)
private abbrev m := delay V
private abbrev pair := Term.app (.app y (.app x x)) (.app (.app x y) y)
private abbrev chain := Term.lam (.app y (.app y x))

private theorem accepted (step : Develop a A)
    (ok : (normalDevelopment (inst b A)).isSome = true) : Ready b a := by
  cases h : normalDevelopment (inst b A) with
  | none => simp [h] at ok
  | some w => exact ⟨A,w,step,(normalDevelopment_iff.mp h)⟩

private theorem tick (t : Term) : Develop (delay t) t :=
  .beta (.refl x) (.refl t) (by decide)

-- m ⇒ V ⇒ λy.z y, with V still reducible and m itself an application.
example : 0 < redexes V ∧ 0 < redexes m := by decide
example : ¬ BatchSpec.Ready pair m :=
  fun h => (by decide : redexes m ≠ 0) h.1

theorem exact_type : F1.HasType [] (context 1) m (.all .star (.arr (.var 0) (.var 0))) :=
  RoundPair.identity_input (k := 1) (tick V) (tick etaBody)
    rfl (by decide) (by intro a h; cases h) (by decide)

private theorem goodPair : ∀ t ∈ [I,m], Ready pair t ∧ freeWidth t ≤ 1 := by
  intro t h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl
  · exact ⟨accepted (.refl I) (by decide),by decide⟩
  · exact ⟨accepted (tick V) (by decide),by decide⟩

-- The positive path and the typing concern the same unreduced inputs.
theorem path : ∃ a c w, Develop (program pair [I,m]) a ∧
    Develop a c ∧ Develop c w ∧ redexes w = 0 :=
  BatchFull.three (by decide) (by decide) (fun v h => (goodPair v h).1)

example : freeWidth (.lam (program pair [I,m])) = 0 := by decide
theorem closed : F1.HasType [] [] (.lam (program pair [I,m])) (.arr bottom bottom) :=
  .lam (.all (.var rfl)) (BatchFull.at_bottom (k := 0) rfl (by decide) _ (by decide) goodPair)

-- Same declaration for two different lists, including unfinished active
-- and returning inputs below a binder, and two different context sizes.
theorem same : ∃ p, F1.HasType [] (context 1) (.lam chain) p ∧
    F1.HasType [] (p :: context 1) (RoundPairSelf.body [delay D,delay L]) bottom ∧
    F1.HasType [] (p :: context 5) (RoundPairSelf.body [delay (.var 4),I]) bottom := by
  obtain ⟨p,h⟩ := BatchFull.shared (b := chain) rfl (by decide)
  have a : ∀ t ∈ [delay D,delay L], Ready chain t ∧ freeWidth t ≤ 1 := by
    intro t mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl
    · exact ⟨accepted (tick D) (by decide),by decide⟩
    · exact ⟨accepted (tick L) (by decide),by decide⟩
  obtain ⟨supply,left⟩ := h _ 0 (by decide) a
  refine ⟨p,supply,left,(h _ 4 (by decide) ?_).2⟩
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl
  · exact ⟨accepted (tick (.var 4)) (by decide),by decide⟩
  · exact ⟨accepted (.refl I) (by decide),by decide⟩

-- When x is returned without being called, an application V may finish
-- as a lambda. At x z that same intermediate input leaves a redex.
private abbrev late := Term.app (delay I) I
theorem returned : Ready x late :=
  accepted (.app (tick I) (.refl I)) (by decide)

example : F1.Typable (program x [late]) := by
  apply BatchFull.typable rfl (by decide)
  intro t h
  simp only [List.mem_singleton] at h
  exact h.symm ▸ returned

example : normalDevelopment (inst (.app x y) (delay I)) = none := by decide
example : normalDevelopment (inst pair D) = none := by decide
example : normalDevelopment (inst pair L) = none := by decide
example : F1.Typable (program pair []) := BatchFull.typable rfl (by decide) _ (by simp)

#print axioms BatchFull.uniform
#print axioms BatchFull.shared
#print axioms BatchFull.typable
#print axioms BatchFull.three
#print axioms closed
#print axioms same
end BatchFullReview
