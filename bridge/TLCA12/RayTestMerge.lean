import TLCA12.RayTestLocal

/-! Align two height assignments at one vertex by adding constants.
Their pointwise minimum can satisfy both sets of demands there. -/
namespace TLCA12.Offset.RayTest
open FomegaCollapse Scheme Network Adapter WalkTest CrossTest PairShape.Probe

variable {X V E : Type} {D : Alphabet X} {G : Diagram V E X}
  {s t : List X} {p : List E} {e : E} {u v : V} {x : X} {i j n : Nat}

variable [DecidableEq X] {R P Q : V → E → Prop}

theorem merge (u : V) (a : Solved G x P) (b : Solved G x Q)
    (both : ∀ v e, R v e → v ≠ u → P v e ∧ Q v e)
    (cover : ∀ e, R u e → P u e ∨ Q u e) :
    Solved G x R := by
  obtain ⟨h,f⟩ := a
  obtain ⟨k,g⟩ := b
  refine ⟨fun v => min (h v + k u) (k v + h u),?_⟩
  intro v e he
  simp only [Cost]
  by_cases eq : v = u
  · subst v
    rcases cover e he with l|r
    · have m := f _ _ l
      unfold Cost at m
      omega
    · have m := g _ _ r
      unfold Cost at m
      omega
  · obtain ⟨l,r⟩ := both v e he eq
    have m := f _ _ l
    have n := g _ _ r
    unfold Cost at m n
    omega

def Only (R : V → E → Prop) (v : V) (xs : List E) (u : V) (e : E) :=
  R u e ∧ (u = v → e ∈ xs)

theorem combine (v : V) (xs : List E)
    (base : Solved G x (Only R v []))
    (one : ∀ e, Solved G x (Only R v [e])) :
    Solved G x (Only R v xs) := by
  induction xs with
  | nil => exact base
  | cons e xs ih =>
    apply merge v (one e) ih
    · intro w f h ne
      exact ⟨⟨h.1,fun a => False.elim (ne a)⟩,⟨h.1,fun a => False.elim (ne a)⟩⟩
    · intro f h
      rcases List.mem_cons.mp (h.2 rfl) with rfl|m
      · exact .inl ⟨h.1,fun _ => List.mem_cons_self⟩
      · exact .inr ⟨h.1,fun _ => m⟩

end TLCA12.Offset.RayTest
