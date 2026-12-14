import TLCA12.CrossTestCriterion

/-! Ordinary solutions have no common bound on their orders in general.
At one cut, only the finitely many premises of that cut need a bound. -/
namespace TLCA12.Offset.CrossTest
open FomegaCollapse Scheme Return WalkTest

variable {X V E : Type} {D : Alphabet X} {G : Diagram V E X}
  {s t : List X} {p : List E} {e : E} {v : V} {K : List Kind} {r : Nat}

variable {q h : List E} {w : List (E ⊕ E)} {f : E}

open Network
variable {A : V → Con K .star}

private theorem localBound (vs : List V) {y : V → Tm}
    (g : ∀ u, Omega [bot K] (y u) (A u)) :
    ∃ i, ∀ u ∈ vs, Ranked i [bot K] (y u) (A u) := by
  induction vs with
  | nil => exact ⟨0,by simp⟩
  | cons u vs ih =>
    obtain ⟨i,h⟩ := (g u).finite_order
    obtain ⟨j,t⟩ := ih
    refine ⟨max i j,?_⟩
    intro a m
    rcases List.mem_cons.mp m with rfl | m
    · exact h.mono (Nat.le_max_left ..)
    · exact (t a m).mono (Nat.le_max_right ..)

variable [DecidableEq E]

theorem plainFeed (D : Alphabet X) (sol : Solves G.d (terms G p q) A)
    (n : Nat) (v : V) :
    ∃ σ, (∀ t, Feeds D G p q v t n σ) ∧
      Omega [bot K] ((pairTest G p q v).sub σ) (A v) := by
  induction n generalizing v with
  | zero =>
    obtain ⟨i,h⟩ := (sol v _ rfl).finite_order
    refine ⟨fun _ => .var 0,?_,(h.cut _ ?_).omega⟩
    · intro t e he w _
      exact ⟨fun _ _ lt => False.elim (Nat.not_lt_zero _ lt),
        fun _ _ lt => False.elim (Nat.not_lt_zero _ lt)⟩
    · intro k T _ fit
      exact .inst T (.var rfl botFits) fit
  | succ n ih =>
    obtain ⟨τ,ok⟩ := Classical.axiomOfChoice ih
    let y u := (pairTest G p q u).sub (τ u)
    let σ (k : Nat) := (((G.slots v)[k]?).map (fun e => y (G.src e))).getD (.var 0)
    refine ⟨σ,?_,?_⟩
    · intro t e he w _
      simp only [σ,position he,Option.map_some,Option.getD_some]
      exact observe ((ok (G.src e)).1 _)
    · obtain ⟨i,hi⟩ := localBound (A := A) (y := y) (G.d v) (fun u => (ok u).2)
      obtain ⟨j,hj⟩ := (sol v _ rfl).finite_order
      apply Ranked.omega (r := max i j)
      apply (hj.mono (Nat.le_max_right i j)).cut
      intro k T look _
      simp only [Diagram.d,List.getElem?_map,Option.map_eq_some_iff] at look
      obtain ⟨u,⟨e,he,rfl⟩,rfl⟩ := look
      have hu : G.src e ∈ G.d v := List.mem_map.mpr ⟨e,List.mem_of_getElem? he,rfl⟩
      simpa only [σ,he,Option.map_some,Option.getD_some] using
        (hi _ hu).mono (Nat.le_max_left i j)

end TLCA12.Offset.CrossTest
