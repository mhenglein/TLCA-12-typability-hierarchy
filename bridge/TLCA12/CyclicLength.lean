import TLCA12.Dual

/-!
Arithmetic boundary cases for the length abstraction used in cyclic
two-sided substitution networks.

The general finite-graph dichotomy is tracked in issue #268.  The unit
self-loop below is fully checked here.  It isolates the sign convention:
the loop is stable exactly when its giving length is at least its taking
length.  In the opposite direction the loop itself is a growing witness.
-/
namespace TLCA12.Offset.Cyclic

open TLCA12.Offset Network

variable {V E X : Type}

def Stable (G : Diagram V E X) (a b : E → Nat) (l t : V → Nat) : Prop :=
  ∀ v,
    (∀ e ∈ G.slots v, b e + (l (G.src e) - a e) ≤ l v) ∧
      (l v = 0 ∨
        ∃ e ∈ G.slots v,
          l v = b e + (l (G.src e) - a e) ∧
            (l v = b e ∨ t (G.src e) < t v))

def Growing (G : Diagram V E X) (a b : E → Nat) : Prop :=
  ∃ (l t : V → Nat) (P : V → Prop),
    (∃ v, P v) ∧
      ∀ v, P v →
        ∃ e ∈ G.slots v, P (G.src e) ∧
          (l v + a e < l (G.src e) + b e ∨
            (l v + a e = l (G.src e) + b e ∧ t (G.src e) < t v))

def unitLoop : Diagram Unit Unit X where
  slots := fun _ => [()]
  src := fun _ => ()
  give := fun _ => []
  take := fun _ => []

theorem stable_of_edgeless (G : Diagram V E X) (a b : E → Nat)
    (h : ∀ v, G.slots v = []) :
    ∃ l t : V → Nat, Stable G a b l t := by
  refine ⟨fun _ => 0, fun _ => 0, ?_⟩
  intro v
  rw [h v]
  simp

theorem unitLoop_stable_iff (a b : Nat) :
    (∃ l t : Unit → Nat, Stable (unitLoop (X := X)) (fun _ => a) (fun _ => b) l t) ↔
      b ≤ a := by
  constructor
  · rintro ⟨l, t, h⟩
    have hh := (h ()).1 () (by
      change () ∈ [()]
      exact List.mem_cons.mpr (Or.inl rfl))
    by_cases hz : l () = 0
    · have : b = 0 := by simpa [hz] using hh
      omega
    · have hs := (h ()).2
      rcases hs with hzero | ⟨e, he, heq, hlast⟩
      · exact (hz hzero).elim
      · have he' : e = () := List.mem_singleton.mp he
        subst e
        by_cases hbase : l () = b
        · have hh' : b + (b - a) ≤ b := by simpa [hbase] using hh
          omega
        · have ht : t () < t () := hlast.resolve_left (by
            simpa using hbase)
          exact False.elim (Nat.lt_irrefl _ ht)
  · intro hba
    refine ⟨fun _ => b, fun _ => 0, ?_⟩
    intro v
    cases v
    constructor
    · intro e he
      have ee : e = () := List.mem_singleton.mp he
      subst e
      simp [Nat.sub_eq_zero_of_le hba]
    · by_cases hb : b = 0
      · exact Or.inl hb
      · right
        refine ⟨(), (by
          change () ∈ [()]
          exact List.mem_cons.mpr (Or.inl rfl)), ?_, Or.inl rfl⟩
        simp [Nat.sub_eq_zero_of_le hba]

theorem unitLoop_growing_of_lt {a b : Nat} (hab : a < b) :
    Growing (unitLoop (X := X)) (fun _ => a) (fun _ => b) := by
  refine ⟨fun _ => 0, fun _ => 0, fun _ => True, ⟨(), trivial⟩, ?_⟩
  intro v hv
  refine ⟨(), (by
    change () ∈ [()]
    exact List.mem_cons.mpr (Or.inl rfl)), trivial, ?_⟩
  exact Or.inl (by simpa using hab)

theorem unitLoop_not_growing_of_le {a b : Nat} (hba : b ≤ a) :
    ¬ Growing (unitLoop (X := X)) (fun _ => a) (fun _ => b) := by
  rintro ⟨l, t, P, ⟨v, hv⟩, hp⟩
  cases v
  obtain ⟨e, he, hpe, hlt | heq⟩ := hp () hv
  · have ee : e = () := List.mem_singleton.mp he
    subst e
    have hlt' : l () + a < l () + b := by simpa using hlt
    omega
  · have ee : e = () := List.mem_singleton.mp he
    subst e
    have htime : t () < t () := heq.2
    exact Nat.lt_irrefl _ htime

theorem unitLoop_dichotomy (a b : Nat) :
    (∃ l t : Unit → Nat, Stable (unitLoop (X := X)) (fun _ => a) (fun _ => b) l t) ∨
      Growing (unitLoop (X := X)) (fun _ => a) (fun _ => b) := by
  by_cases hba : b ≤ a
  · exact Or.inl ((unitLoop_stable_iff (X := X) a b).2 hba)
  · exact Or.inr (unitLoop_growing_of_lt (X := X) (Nat.lt_of_not_ge hba))

end TLCA12.Offset.Cyclic
