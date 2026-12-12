import FrontierResearch.Lowering.Mix
import FrontierResearch.Lowering.NestClosure

/-!
From formal/ run
  lake build FrontierResearch.Lowering.Mix FrontierResearch.Lowering.NestClosure
  lake env lean -t 0 ../reviews/2026-12-12-mix.lean

Read back #191 without the convenience predicates. Check a source with
a protected argument, a one-only identity and an unfinished supplier.
-/
namespace MixedDepthClient
open FrontierResearch FrontierResearch.Problem5 FrontierResearch.Problem5.Omega
open FrontierResearch.Lowering Subject SingleRedex FixedOperator NormalHead
open CriticalDemands (context)
open FreeHeadLowering (bottom)
open NestPath (expand Ends program)

/-- No Fω premise, common expansion witness, or two-call requirement
on one-call entries. Width is quantified after the operator's type. -/
theorem literal (nf : redexes b = 0) (used : 0 < occurrences 0 b) :
    ∃ p, ∀ (xs : List (Nat × Term)) (n : Nat), freeWidth (.lam b) ≤ n+1 →
      (∀ a ∈ xs, 0 < a.1 ∧
        (∃ V w, Develop a.2 V ∧ Develop (expand b a.1 V) w ∧ redexes w = 0) ∧
        freeWidth a.2 ≤ n+1) →
      F1.HasType [] (context (n+1)) (.lam b) p ∧
      F1.HasType [] (p :: context (n+1)) (NestPath.body xs) bottom ∧
      F1.HasType [] (context (n+1)) (.app (.lam (NestPath.body xs)) (.lam b)) bottom ∧
      (xs ≠ [] → ∃ a c w, Develop (program b xs) a ∧ Develop a c ∧
        Develop c w ∧ redexes w = 0) := Mix.own_tests nf used

/-- For every positive k, testing just min(k,2) is equivalent. -/
theorem test (nf : redexes b = 0) (used : 0 < occurrences 0 b) (k : Nat) :
    Ends b (k+1) m ↔ Ends b (min (k+1) 2) m := by
  cases k with
  | zero => exact Iff.rfl
  | succ j =>
    rw [Nat.min_eq_right (show 2 ≤ j+1+1 by omega)]
    constructor
    · exact fun h => NestPath.two.mpr (NestPath.ready used (by omega) h)
    · intro h
      obtain ⟨V,first,all⟩ := (NestClosure.fixed_witness nf used).mp h
      obtain ⟨w,last,nw⟩ := all (j+1)
      exact ⟨V,w,first,last,nw⟩

theorem typable (nf : redexes b = 0) (used : 0 < occurrences 0 b) (xs : List (Nat × Term))
    (ok : ∀ a ∈ xs, 0 < a.1 ∧ Ends b a.1 a.2) : F1.Typable (program b xs) := by
  let widths := xs.map (fun x => freeWidth x.2)
  let k := freeWidth (.lam b) + widths.sum
  have bound : ∀ v ∈ widths, v ≤ widths.sum := by
    unfold widths
    generalize xs.map _ = ws
    intro v mem
    induction ws with
    | nil => contradiction
    | cons a rest ih =>
      rw [List.sum_cons]
      rcases List.mem_cons.mp mem with eq|tail
      · omega
      · have := ih tail
        omega
  obtain ⟨p,h⟩ := literal nf used
  obtain ⟨_,_,typed,_⟩ := h xs k (by unfold k; omega)
    (fun x hx => ⟨(ok x hx).1,(ok x hx).2,by
      have := bound _ (List.mem_map_of_mem (f := fun y : Nat × Term => freeWidth y.2) hx)
      unfold k; omega⟩)
  have kb : F1.HasKind [] bottom .star := .all (.var rfl)
  exact ⟨[],_,_,trivial,fun _ hm => (List.mem_replicate.mp hm).2 ▸ kb,typed⟩

private abbrev I := Term.identity
private abbrev y := Term.var 0
private abbrev x := Term.var 1
private abbrev E := Term.lam (.app x y)
private abbrev raw := Term.app I E
-- U = λx.λy.x ((x y) (x x))
private abbrev B := Term.lam (.app x (.app (.app x y) (.app x x)))
private abbrev calls := [(1,I),(3,raw)]

private theorem tested (h : (normalDevelopment (expand b k v)).isSome = true)
    (first : Develop m v) : Ends b k m := by
  cases e : normalDevelopment (expand b k v) with
  | none => simp [e] at h
  | some w => exact ⟨v,w,first,normalDevelopment_iff.mp e⟩

-- Both restrictions are forced by the body itself.
theorem quiet : MixIdentity.Quiet B := by
  intro v hv
  have lim := BatchShape.limits (b := B) rfl hv
  have inner : BatchSpec.Limits v 1 (.app (.app x y) (.app x x)) := lim.2.1
  exact ⟨fun act => (inner.2.1.2.2.2 rfl act).2.1 rfl,
    fun ret => inner.2.2.1 ret ⟨y,rfl⟩⟩

theorem oneOnly : Ends B 1 I ∧ ¬ Ends B 2 I := by
  refine ⟨tested (v := I) (by decide) (.refl _),?_⟩
  rintro ⟨V,w,d,h,nw⟩
  cases d with
  | lam l =>
    cases l
    have none : normalDevelopment (expand B 2 I) = .none := by decide
    change Develop (expand B 2 I) w at h
    rw [normalDevelopment_iff.mpr ⟨h,nw⟩] at none
    contradiction

private theorem first : Develop raw E := .beta (.var _) (.refl E) (by decide)

theorem original : redexes raw ≠ 0 ∧
    F1.HasType [] (context 1) raw MixSupply.independent := by
  exact ⟨by decide,RoundPair.independent_input first (.refl _) rfl rfl
    (by simp) (by simp) (by decide)⟩

example : NestPath.body calls =
    .app (.app x (.app y (.app y (.app y (rename Nat.succ raw))))) (.app y I) := rfl

theorem example_list :
    F1.Typable (program B calls) ∧
    ∃ a c w, Develop (program B calls) a ∧ Develop a c ∧ Develop c w ∧ redexes w = 0 := by
  have ok : ∀ a ∈ calls, 0 < a.1 ∧ Ends B a.1 a.2 := by
    intro a ha
    simp only [calls,List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl|rfl
    · exact ⟨by decide,oneOnly.1⟩
    · exact ⟨by decide,tested (v := E) (by decide) first⟩
  exact ⟨typable (by decide) (by decide) calls ok,NestPath.three (by decide) (by decide) ok⟩

-- The empty list has a typing even though its outer binder is unused.
example : F1.Typable (program B []) := typable (by decide) (by decide) [] (by simp)

-- #197 is stronger. Here d d means the same bound d on both sides.
private abbrev D := Term.app y (.app y x)
private abbrev L := Term.lam (.lam (.app y x))
theorem self_inputs : Ends D 1 (.lam D) ∧ Ends D 1 L ∧ Ends D 2 Term.selfApp := by
  exact ⟨tested (v := .lam D) (by decide) (.refl _),
    tested (v := L) (by decide) (.refl _),
    tested (v := Term.selfApp) (by decide) (.refl _)⟩

#print axioms literal
#print axioms test
#print axioms typable
#print axioms quiet
#print axioms oneOnly
#print axioms original
#print axioms example_list
#print axioms self_inputs

end MixedDepthClient
