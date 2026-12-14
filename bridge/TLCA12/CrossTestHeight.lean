import TLCA12.CrossTestSharing

/-! Bound the relevant histories locally. Balls are finite because every
vertex reads a finite list, even if there are infinitely many vertices. -/
namespace TLCA12.Offset.CrossTest
open FomegaCollapse Scheme Return WalkTest

variable {X V E : Type} {D : Alphabet X} {G : Diagram V E X}
  {s t : List X} {p : List E} {e : E} {v : V} {K : List Kind} {r : Nat}

variable {q h : List E} {w : List (E ⊕ E)} {f : E}

open PairShape

private def ball (G : Diagram V E X) : Nat → V → List (List E)
  | 0,_ => [[]]
  | n+1,v => [] :: (G.slots v).flatMap fun e => (ball G n (G.src e)).map (List.cons e)

private theorem inBall [DecidableEq E] {n : Nat} (l : live G v p)
    (le : p.length ≤ n) : p ∈ ball G n v := by
  induction n generalizing p v with
  | zero =>
    obtain rfl := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero le)
    exact List.mem_cons_self
  | succ n ih =>
    cases p with
    | nil => exact List.mem_cons_self
    | cons e p =>
      simp only [live,Bool.and_eq_true,decide_eq_true_eq] at l
      apply List.mem_cons_of_mem
      exact List.mem_flatMap.mpr ⟨e,l.1,List.mem_map.mpr
        ⟨p,ih l.2 (Nat.le_of_succ_le_succ le),rfl⟩⟩

private theorem ballBound (D : Alphabet X) (G : Diagram V E X) (ps : List (List E)) :
    ∃ n, ∀ p ∈ ps, (∃ t, ends D G p t) → ∃ t, ends D G p t ∧ t.length ≤ n := by
  induction ps with
  | nil => exact ⟨0,by simp⟩
  | cons p ps ih =>
    obtain ⟨n,prev⟩ := ih
    by_cases run : ∃ t, ends D G p t
    · obtain ⟨t,h⟩ := run
      refine ⟨max t.length n,?_⟩
      intro q hq r
      rcases List.mem_cons.mp hq with rfl|m
      · exact ⟨t,h,Nat.le_max_left ..⟩
      obtain ⟨z,f,le⟩ := prev _ m r
      exact ⟨z,f,Nat.le_trans le (Nat.le_max_right ..)⟩
    · exact ⟨n,List.forall_mem_cons.mpr ⟨fun g => False.elim (run g),prev⟩⟩

theorem shortLocal (b : ∀ v, ∃ n, ∀ u p, LongPath.Route G u p v →
    (∃ s t, Path D G.give G.take p s t) → p.length ≤ n) : ShortEnds D G := by
  classical
  apply shortEnds_iff.mpr
  intro v
  obtain ⟨n,h⟩ := b v
  obtain ⟨k,g⟩ := ballBound D G (ball G n v)
  refine ⟨k,?_⟩
  rintro p l ⟨t,s,r⟩
  obtain ⟨u,route⟩ := active.mp l
  have le := h _ _ route ⟨s,t,r⟩
  exact g _ (inBall l (by simpa using le)) ⟨t,s,r⟩

theorem shortHeights (D : Alphabet X) (h : Heights G.d) : ShortEnds D G := by
  obtain ⟨k,step⟩ := h
  apply shortLocal
  intro v
  refine ⟨k v,?_⟩
  intro u p path run
  clear run
  suffices k u + p.length ≤ k v by omega
  induction path with
  | nil => exact Nat.le_refl _
  | @cons w z e es m _ ih =>
    have lt := step w (G.src e) (List.mem_map.mpr ⟨e,m,rfl⟩)
    rw [List.length_cons]
    omega

end TLCA12.Offset.CrossTest
