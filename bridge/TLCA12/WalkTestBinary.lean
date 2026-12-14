import TLCA12.WalkTestForkTyping

/-! With only two dependent letters and no sending words every
route is feasible. A single assignment can still refute ordinary sharing
at every order, except on the unbranched wirings with heights. -/
namespace TLCA12.Offset.WalkTest
open FomegaCollapse Scheme Return

variable {X V E : Type} {D : Alphabet X} {G : Diagram V E X}
  {s t : List X} {p : List E} {e : E} {v : V} {K : List Kind} {r : Nat}


open Network PairShape

def Shape (G : Diagram V E X) := Heights G.d ∧ Single G

theorem obstruction (h : ¬ Shape G) :
    ∃ b : E → Bool, ∃ m : V → Tm, (∀ v, (m v).Normal) ∧
      (∀ i, At (freeLetters Bool) i (color G b) (fun v => some (m v))) ∧
      ¬ Unbounded G.d (fun v => some (m v)) := by
  by_cases single : Single G
  · obtain ⟨m,n,yes,no⟩ := small G (fun height => h ⟨height,single⟩)
    refine ⟨fun _ => false,m,fun v => (n v).1,?_,no⟩
    intro i
    obtain ⟨K,t,A,B,g⟩ := yes i
    let S : Action (freeLetters Bool) i K :=
      ⟨fun _ => t,fun _ => g.second,fun _ _ h => False.elim (h trivial)⟩
    refine ⟨K,S,A,B,g.out,g.input,g.term,?_⟩
    intro e
    have edge := g.edge e
    rw [Con.sub_id] at edge
    exact edge
  · obtain ⟨b,m,n,yes,no⟩ := forkCounter (G := G) single
    exact ⟨b,m,n,fun i => (yes i).test,no⟩

theorem colorFinite (G : Diagram V E X) (b : E → Bool) :
    PairShape.Probe.FiniteInputs (color G b) := by
  refine ⟨[[false],[true]],fun e => ?_⟩
  simp only [color]
  cases b e <;> simp

theorem ordinary_full (shape : Shape G) (full : Full D G) :
    ∀ p, At D r G p ↔ AtOrder r G.d p := by
  classical
  exact fun _ => Offset.iff_order (schedule_iff.mpr ((common_iff shape.1 shape.2).mpr full))

theorem binary (G : Diagram V E X) (r : Nat) :
    (∀ b : E → Bool, ∀ m : V → Tm, (∀ v, (m v).Normal) →
      At (freeLetters Bool) r (color G b) (fun v => some (m v)) →
      Unbounded G.d (fun v => some (m v))) ↔ Shape G := by
  constructor
  · intro remove
    apply Classical.byContradiction
    intro no
    obtain ⟨b,m,n,yes,bad⟩ := obstruction no
    exact bad (remove b m n (yes r))
  · rintro ⟨k,s⟩ b m _ sol
    have h : Shape (color G b) := ⟨k,s⟩
    exact ((ordinary_full h (colorFull G b) _).mp sol).omega

end TLCA12.Offset.WalkTest
