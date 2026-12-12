import FrontierResearch.Lowering.Nest

namespace NestReview

open FrontierResearch FrontierResearch.Problem5 FrontierResearch.Problem5.Omega
open FrontierResearch.Lowering Subject SingleRedex FixedOperator NormalHead
open CriticalDemands (context)
open FreeHeadLowering (bottom)
open NestCore (Ready)
open NestPath (expand Ends body program)
open NestSpec (chain)

private abbrev x := Term.var 0
private abbrev y := Term.var 1
private abbrev z := Term.var 2
private abbrev I := Term.identity
private abbrev D := Term.selfApp
private abbrev L := Term.lam (.lam (.app x y))
private abbrev delayed (t : Term) := Term.app I t
private abbrev neutral := Term.app x (.app x y)
private abbrev twiceBody := Term.lam (.app y (.app y x))
private abbrev applyBody := Term.lam (.app x (.app y z))
private abbrev mixedBody := Term.lam (.app x (.app y (.app y z)))
private abbrev higher := Term.lam (.lam (.app z (.app x y)))
private abbrev flexible := Term.lam (.app y (.lam (.app x y)))

private theorem tick (v : Term) : Develop (delayed v) v :=
  .beta (.refl x) (.refl v) (by decide)

private theorem tested (step : Develop m V)
    (ok : (normalDevelopment (expand b 2 V)).isSome = true) : Ready b m := by
  cases e : normalDevelopment (expand b 2 V) with
  | none => simp [e] at ok
  | some w => exact ⟨_,w,step,normalDevelopment_iff.mp e⟩

-- The nested premise is a genuine restriction. With λx.x (x z) the
-- single-call test accepts L. Two copies leave a new redex.
example : (normalDevelopment (inst neutral L)).isSome = true := by decide
example : normalDevelopment (expand neutral 2 L) = none := by decide
example : Ready neutral D := tested (.refl D) (by decide)
example : Ready neutral I := tested (.refl I) (by decide)
example : Ready applyBody D := tested (.refl D) (by decide)
example : Ready applyBody I := tested (.refl I) (by decide)

-- A double use, literally. The receiver is z. As in the previous client
-- the list is stored with its last element applied first.
private abbrev both := [(2,I),(2,D)]
private theorem fits : ∀ a ∈ both, 0 < a.1 ∧ Ready neutral a.2 ∧ freeWidth a.2 ≤ 1 := by
  intro a mem
  simp only [both,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact ⟨by decide,tested (.refl I) (by decide),by decide⟩
  · exact ⟨by decide,tested (.refl D) (by decide),by decide⟩

example : body both = .app (.app y (.app x (.app x D))) (.app x (.app x I)) := rfl

theorem closed : F1.HasType [] [] (.lam (program neutral both)) (.arr bottom bottom) :=
  .lam (.all (.var rfl)) (Nest.at_bottom (k := 0) rfl (by decide) _ (by decide) fits)

example : freeWidth (.lam (program neutral both)) = 0 := by decide

theorem path : ∃ a c w, Develop (program neutral both) a ∧ Develop a c ∧
    Develop c w ∧ redexes w = 0 :=
  NestPath.three (by decide) (by decide) (by
    intro a h
    have eq : a.1 = 2 := by
      simp only [both,List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with rfl|rfl <;> rfl
    exact ⟨(fits a h).1, by rw [eq]; exact (fits a h).2.1⟩)

-- The same type serves every depth at once, with different arguments,
-- lists and widths. Both inputs in the first list start as redexes.
theorem same : ∃ p, F1.HasType [] (context 1) (.lam twiceBody) p ∧
    (∀ j : Nat, F1.HasType [] (p :: context 1)
      (body [(j+1,delayed D),(2,delayed L)]) bottom) ∧
    F1.HasType [] (p :: context 5) (body [(7,.var 4),(3,I)]) bottom := by
  obtain ⟨p,h⟩ := Nest.shared (b := twiceBody) rfl (by decide)
  refine ⟨p,(h [] 0 (by decide) (by simp)).1,?_,?_⟩
  · intro j
    refine (h _ 0 (by decide) ?_).2
    intro a mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl
    · exact ⟨Nat.succ_pos _,tested (tick D) (by decide),by change freeWidth (delayed D) ≤ 1; decide⟩
    · exact ⟨by decide,tested (tick L) (by decide),by decide⟩
  · refine (h _ 4 (by decide) ?_).2
    intro a mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl
    · exact ⟨by decide,tested (.refl (.var 4)) (by decide),by decide⟩
    · exact ⟨by decide,tested (.refl I) (by decide),by decide⟩

-- A reducible intermediate beneath a lambda, then a free variable
-- shared with the receiver. Shifting adds one to that variable's index.
private abbrev unfinished := Term.lam (delayed (.app y x))
private abbrev raw := delayed unfinished
example : 0 < redexes raw ∧ 0 < redexes unfinished := by decide
example : body [(2,raw)] = .app y (.app x (.app x
    (delayed (.lam (delayed (.app z x)))))) := rfl
example : F1.Typable (program neutral [(2,raw)]) := by
  apply Nest.typable rfl (by decide)
  intro a mem
  obtain rfl := List.mem_singleton.mp mem
  exact ⟨by decide,tested (tick unfinished) (by decide)⟩

-- The actual expansion hypothesis gives a path, too, at unequal depths.
theorem unequal : F1.Typable (program applyBody [(2,D),(3,I)]) ∧
    ∃ a c w, Develop (program applyBody [(2,D),(3,I)]) a ∧ Develop a c ∧
      Develop c w ∧ redexes w = 0 := by
  apply Nest.of_expansions rfl (by decide) (by decide)
  intro x h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact ⟨by decide,tested (.refl D) (by decide)⟩
  · have step : (normalDevelopment (expand applyBody 3 I)).isSome = true := by decide
    exact ⟨by decide,I,_,.refl I,normalDevelopment_iff.mp (Option.some_get step).symm⟩

-- Test the shape restrictions under extra binders and additional arguments.
private abbrev flat := Term.lam (.app (.app y x) x)
private abbrev passive := Term.lam (.app y x)
private abbrev polyBody := Term.lam (.app (.app z (.app (.app y I) z)) x)
private abbrev idBody := Term.lam (.app (.app (.app z (.app (.app y z) z)) (.app y I)) x)
example : Ready flat D := tested (.refl D) (by decide)
example : Ready idBody I := tested (.refl I) (by decide)
example : Ready polyBody passive := tested (.refl passive) (by decide)
example : normalDevelopment (expand polyBody 2 I) = none := by decide
example : Ready mixedBody L := tested (.refl L) (by decide)
example : Ready mixedBody D := tested (.refl D) (by decide)
example : Ready higher D := tested (.refl D) (by decide)
example : Ready higher L := tested (.refl L) (by decide)
example : Ready flexible I := tested (.refl I) (by decide)
example : normalDevelopment (expand flexible 2 D) = none := by decide
example : F1.Typable (program neutral []) := Nest.typable rfl (by decide) _ (by simp)

#print axioms Nest.twice
#print axioms Nest.uniform
#print axioms Nest.shared
#print axioms Nest.typable
#print axioms Nest.of_expansions
#print axioms closed
#print axioms same
end NestReview
