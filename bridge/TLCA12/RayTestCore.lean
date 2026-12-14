import TLCA12.RayTestLocal

/-! For single choices, vertices where the local problem fails have
chosen predecessors at which it also fails. No global finiteness is needed. -/
namespace TLCA12.Offset.RayTest
open FomegaCollapse Scheme Network Adapter WalkTest CrossTest PairShape.Probe

variable {X V E : Type} {D : Alphabet X} {G : Diagram V E X}
  {s t : List X} {p : List E} {e : E} {u v : V} {x : X} {i j n : Nat}

variable {R : V → E → Prop}

private theorem first (p : Up G R v u) :
    u = v ∨ ∃ e, R v e ∧ Up G R (G.src e) u := by
  induction p with
  | here => exact .inl rfl
  | step _ a ih =>
    rcases ih with rfl|⟨e,b,h⟩
    · exact .inr ⟨_,a,.here⟩
    · exact .inr ⟨e,b,.step h a⟩

variable [DecidableEq X]

private theorem bad (det : Single R) (fail : ¬ Near G x R v) :
    ∃ e, R v e ∧ ¬ Near G x R (G.src e) := by
  classical
  by_cases has : ∃ e, R v e
  · obtain ⟨e,a⟩ := has
    refine ⟨e,a,?_⟩
    rintro ⟨h,b⟩
    apply fail
    by_cases loop : Up G R (G.src e) v
    · exact ⟨h,fun u p => b u (loop.trans p)⟩
    let k (u) := if u = v then h (G.src e) + (G.take e).count x else h u
    have same (u) (p : Up G R (G.src e) u) : k u = h u :=
      ite_eq_right (fun eq : u = v => loop (eq ▸ p))
    refine ⟨k,?_⟩
    intro u p f g
    rcases first p with rfl|⟨i,c,d⟩
    · obtain rfl := det u f e g a
      unfold Cost
      rw [same _ .here,show k u = _ from ite_eq_left (Eq.refl u)]
      exact Nat.le_add_right ..
    · obtain rfl := det v i e c a
      unfold Cost
      rw [same _ d,same _ (.step d g)]
      exact b u d f g
  · apply False.elim
    apply fail
    refine ⟨fun _ => 0,?_⟩
    intro u p e a
    rcases first p with rfl|⟨i,c,_⟩
    · exact False.elim (has ⟨e,a⟩)
    · exact False.elim (has ⟨i,c⟩)

theorem core (det : Single R) (no : ¬ Solved G x R) :
    ∃ U : V → Prop, (∀ v, U v → ∃ e, R v e ∧ U (G.src e)) ∧
      ¬ ∃ h, ∀ v, U v → ∀ e, R v e → Cost G x h v e := by
  let U (v) := ¬ Near G x R v
  have next : ∀ v, U v → ∃ e, R v e ∧ U (G.src e) := fun _ m => bad det m
  refine ⟨U,next,?_⟩
  rintro ⟨h,b⟩
  apply no
  apply solved_iff.mpr
  intro v
  apply Classical.byContradiction
  intro miss
  have all {u} (p : Up G R v u) : U u := by
    induction p with
    | here => exact miss
    | @step u e _ a ih =>
      obtain ⟨f,m,d⟩ := next u ih
      rwa [det u e f a m]
  exact miss ⟨h,fun u p => b u (all p)⟩

end TLCA12.Offset.RayTest
