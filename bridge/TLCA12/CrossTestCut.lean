import TLCA12.CrossTestObserve

/-! Choose a predecessor once per port, using bottom if the port
cannot finish at t. Cancellation makes this choice work for every
history through the port. The replacement depth alone bounds recursion. -/
namespace TLCA12.Offset.CrossTest
open FomegaCollapse Scheme Return WalkTest

variable {X V E : Type} {D : Alphabet X} {G : Diagram V E X}
  {s t : List X} {p : List E} {e : E} {v : V} {K : List Kind} {r : Nat}

variable {q h : List E} {w : List (E ⊕ E)} {f : E}

variable [DecidableEq E] {n : Nat} {x : Tm} {σ : Nat → Tm}

variable {S : Action D r K} {A : V → Con K .star} {B : E → Con K .star}

omit [DecidableEq E] in
private theorem fill {T : Con K .star} (fit : T.Fits r) :
    Ranked r [bot K] (.var 0) T := .inst T (.var rfl botFits) fit

theorem transport (g : Realizes G (terms G p q) S A B) {w : List X}
    (eq : Same D t (G.take e ++ w))
    (arg : Ranked r [bot K] x (S.run (G.give e ++ w) (A (G.src e)))) :
    Ranked r [bot K] x (S.run t (B e)) := by
  have use := act (g.edge e) S w
  rw [← S.apply_append,← S.apply_append] at use
  apply Ranked.conv _ (S.congr eq.symm _) (S.fit _ (g.input e))
  apply use.cut (fun _ => x)
  intro k U look _
  cases k with
  | zero => cases look; exact arg
  | succ k => simp at look

theorem simultaneous [DecidableEq X] (g : Realizes G (terms G p q) S A B)
    (n : Nat) (v : V) (t : List X) :
    ∃ σ, Feeds D G p q v t n σ ∧
      Ranked r [bot K] ((pairTest G p q v).sub σ) (S.run t (A v)) := by
  classical
  induction n generalizing v t with
  | zero =>
    have term := (g.term v _ rfl).sub (S.seq t) (S.bound _)
    rw [S.seq_eq] at term
    refine ⟨fun _ => .var 0,?_,term.cut _ (fun _ _ _ fit => fill fit)⟩
    intro e he w _
    exact ⟨fun _ _ lt => False.elim (Nat.not_lt_zero _ lt),
      fun _ _ lt => False.elim (Nat.not_lt_zero _ lt)⟩
  | succ n ih =>
    have one (e : E) : ∃ x, Ready D G p q e t (n+1) x ∧ Ranked r [bot K] x (S.run t (B e)) := by
      by_cases div : Adapter.Divides D (G.take e) t
      · obtain ⟨w,eq⟩ := div
        obtain ⟨τ,feed,term⟩ := ih (G.src e) (G.give e ++ w)
        refine ⟨_,?_,transport g eq term⟩
        intro z same
        have prev := ((Return.cancel (eq.symm.trans same)).symm.pre (G.give e))
        have obs := observe feed
        exact ⟨fun h hp lt l a => obs.1 h hp lt l (changeEnd a prev),
          fun h hq lt l a => obs.2 h hq lt l (changeEnd a prev)⟩
      · exact ⟨_,fun w h => False.elim (div ⟨w,h⟩),fill (S.fit _ (g.input e))⟩
    obtain ⟨y,hy⟩ := Classical.axiomOfChoice one
    let σ (k : Nat) := (((G.slots v)[k]?).map y).getD (.var 0)
    refine ⟨σ,?_,?_⟩
    · intro e he
      simpa only [σ,position he,Option.map_some,Option.getD_some] using (hy e).1
    · have term := (g.term v _ rfl).sub (S.seq t) (S.bound _)
      rw [S.seq_eq] at term
      apply term.cut
      intro k U look _
      simp only [List.getElem?_map,Option.map_eq_some_iff,S.seq_eq] at look
      obtain ⟨e,⟨a,ha,rfl⟩,rfl⟩ := look
      simpa only [σ,ha,Option.map_some,Option.getD_some] using (hy a).2

end TLCA12.Offset.CrossTest
