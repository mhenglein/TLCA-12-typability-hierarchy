import TLCA12.LiftSiteCriterion

/-! An overlapping two-port example for the lift-site criterion.

The first port gives `a` and takes `b`; the second gives `bb` and takes
`c`.  The two middle words are distinct but compatible, so they receive one
color.  The resulting three-site graph is a chain even though the original
one-vertex diagram is not schedulable.
-/
namespace TLCA12.Offset.LiftSite.Example

open FomegaCollapse Scheme Network Return
open TLCA12.Offset

inductive Letter where
  | a
  | b
  | c
  deriving DecidableEq, Repr

inductive Color where
  | a
  | b
  | c
  deriving DecidableEq, Repr

def free : Alphabet Letter :=
  { dep := fun _ _ => True
    same := fun _ => trivial
    flip := fun _ => trivial }

instance : DecidableRel free.dep := fun _ _ => isTrue trivial

def diagram : Diagram Unit Bool Letter where
  slots _ := [false, true]
  src _ := ()
  give e := if e then [.b, .b] else [.a]
  take e := if e then [.c] else [.b]

def mark : Mark diagram Color where
  send e := if e then .b else .a
  recv e := if e then .c else .b

private theorem finiteVertices : FiniteGraph Unit := by
  exact ⟨[()], by simp, by simp⟩

private theorem finitePorts : FiniteGraph Bool := by
  exact ⟨[false, true], by decide, by intro e; cases e <;> simp⟩

private theorem finiteColors : FiniteGraph Color := by
  exact ⟨[.a, .b, .c], by decide, by intro col; cases col <;> simp⟩

theorem middle_compatible :
    Compatible free [.b] [.b, .b] ∧ [.b] ≠ ([.b, .b] : List Letter) := by
  constructor
  · intro x y _
    cases x <;> cases y <;> simp [watch, Comparable]
  · decide

theorem mark_matches : mark.Matches free := by
  intro es u col hu v col' hv compatible
  obtain ⟨e, he, hu⟩ := List.mem_flatMap.mp hu
  obtain ⟨f, hf, hv⟩ := List.mem_flatMap.mp hv
  cases e <;> cases f <;>
    simp [mark, diagram] at hu hv ⊢ <;>
    rcases hu with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases hv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        first
        | rfl
        | have e1 := compatible .a .b trivial
          have e2 := compatible .a .c trivial
          have e3 := compatible .b .c trivial
          simp [watch, Comparable] at e1 e2 e3

private theorem free_same_eq {u v : List Letter} (h : Same free u v) : u = v := by
  induction h with
  | refl => rfl
  | cons _ ih => cases ih; rfl
  | swap h => exact (h trivial).elim
  | trans _ _ ih jh => exact ih.trans jh

theorem not_schedulable : ¬ Schedulable free diagram := by
  rintro ⟨s, plan⟩
  obtain ⟨w, z, htake, hgive⟩ := plan () false (by simp [diagram])
  have take : s () = [Letter.b] ++ w := by
    simpa [diagram] using free_same_eq htake
  have give : [Letter.a] ++ w = s () ++ z := by
    simpa [diagram] using free_same_eq hgive
  rw [take] at give
  cases w <;> simp at give

def siteWord : Unit × Color → List Letter
  | (_, .a) => []
  | (_, .b) => [.b]
  | (_, .c) => [.c]

theorem schedulable : Schedulable free mark.sites := by
  refine ⟨siteWord, ?_⟩
  intro z e he
  rcases z with ⟨u, col⟩
  cases u
  cases col with
  | a => simp [Mark.sites, mark, diagram] at he
  | b =>
      have he' : e = false := by
        simpa [Mark.sites, mark, diagram] using he
      subst e
      exact ⟨[], [Letter.a], Same.refl _, Same.refl _⟩
  | c =>
      have he' : e = true := by
        simpa [Mark.sites, mark, diagram] using he
      subst e
      exact ⟨[], [Letter.b], Same.refl _, Same.refl _⟩

def colorRank : Color → Nat
  | .a => 0
  | .b => 1
  | .c => 2

private theorem edge_rank {u v : Unit × Color}
    (h : u ∈ mark.sites.d v) : colorRank u.2 + 1 = colorRank v.2 := by
  rcases u with ⟨u, cu⟩
  rcases v with ⟨v, cv⟩
  cases u
  cases v
  cases cu <;> cases cv <;>
    simp [Diagram.d, Mark.sites, mark, diagram, colorRank] at h ⊢

private theorem walk_rank {s t : Unit × Color} {n : Nat}
    (w : Walk mark.sites.d s t n) : colorRank s.2 + n = colorRank t.2 := by
  induction w with
  | nil => rfl
  | @snoc u v n w h ih =>
      have step := edge_rank h
      omega

theorem sites_acyclic : Acyclic mark.sites.d := by
  intro z hz
  obtain ⟨n, w⟩ := hz
  have e := walk_rank w
  omega

theorem universal_descent (r : Nat) (hr : 1 ≤ r) :
    Lowers (fun i => At free i diagram) r :=
  (Mark.criterion finiteVertices finitePorts finiteColors mark_matches schedulable hr).mpr
    sites_acyclic

private theorem edge_ab :
    ((), Color.a) ∈ mark.sites.d ((), Color.b) := by
  simp [Diagram.d, Mark.sites, mark, diagram]

private theorem edge_bc :
    ((), Color.b) ∈ mark.sites.d ((), Color.c) := by
  simp [Diagram.d, Mark.sites, mark, diagram]

private theorem two_site_walk :
    Walk mark.sites.d ((), Color.a) ((), Color.c) 2 := by
  exact .snoc (.snoc .nil edge_ab) edge_bc

private theorem junctions : mark.Junctions free :=
  Mark.junctions mark_matches

theorem feasible_two :
    ∃ v z es s t, es.length = 2 ∧ LongPath.Route diagram v es z ∧
      Path free diagram.give diagram.take es s t := by
  have h := (Mark.positive_iff junctions schedulable 1).mpr
    ⟨((), Color.a), ((), Color.c), two_site_walk⟩
  simpa using h

private theorem no_three_site_walk :
    ¬ ∃ a b, Walk mark.sites.d a b 3 := by
  rintro ⟨a, b, w⟩
  have h := walk_rank w
  rcases a with ⟨u, ca⟩
  rcases b with ⟨v, cb⟩
  cases u
  cases v
  cases ca <;> cases cb <;> simp [colorRank] at h

theorem no_feasible_three :
    ¬ (∃ v z es s t, es.length = 3 ∧ LongPath.Route diagram v es z ∧
      Path free diagram.give diagram.take es s t) := by
  intro h
  have w := (Mark.positive_iff junctions schedulable 2).mp (by simpa using h)
  exact no_three_site_walk w

end TLCA12.Offset.LiftSite.Example
