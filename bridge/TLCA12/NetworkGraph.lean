import Std

/-!
Finite input lists describe directed edges. The type of vertices need not
have a built-in enumeration. Finiteness enters only in the sorting lemma.
-/
namespace TLCA12.Network

variable {V : Type} {d : V → List V} {s u v : V} {m n : Nat}

/-- A walk from s to v of length n, following edges from input to output. -/
inductive Walk (d : V → List V) (s : V) : V → Nat → Prop where
  | nil : Walk d s s 0
  | snoc {u v : V} {n : Nat} : Walk d s u n → u ∈ d v → Walk d s v (n+1)

def Before (d : V → List V) (u v : V) := ∃ n, Walk d u v (n+1)

def Acyclic (d : V → List V) := ∀ v, ¬ Before d v v

theorem Walk.append (p : Walk d s u m) (q : Walk d u v n) :
    Walk d s v (m+n) := by
  induction q with
  | nil => exact p
  | snoc _ e ih => exact .snoc ih e

theorem Before.trans (p : Before d s u) (q : Before d u v) : Before d s v := by
  obtain ⟨i, hp⟩ := p
  obtain ⟨j, hq⟩ := q
  exact ⟨i+1+j, hp.append hq⟩

/-- The stack is newest first. Each entry must be fresh, with inputs already on it. -/
def Plan (d : V → List V) : List V → List V → Prop
  | _, [] => True
  | past, v :: todo => v ∉ past ∧ (∀ u ∈ d v, u ∈ past) ∧ Plan d (v :: past) todo

def FiniteGraph (V : Type) := ∃ xs : List V, xs.Nodup ∧ ∀ v, v ∈ xs

private theorem minimal (h : Acyclic d) (xs : List V) (hne : xs ≠ []) :
    ∃ v ∈ xs, ∀ u ∈ xs, ¬ Before d u v := by
  classical
  induction xs with
  | nil => contradiction
  | cons a xs ih =>
    by_cases e : xs = []
    · subst xs
      exact ⟨a, by simp, by simpa using h a⟩
    obtain ⟨b,hb,minb⟩ := ih e
    by_cases ha : Before d a b
    · refine ⟨a, by simp, ?_⟩
      intro u hu h'
      rcases List.mem_cons.mp hu with rfl | hx
      · exact h u h'
      · exact minb _ hx (h'.trans ha)
    · refine ⟨b, List.mem_cons_of_mem _ hb, ?_⟩
      intro u hu
      rcases List.mem_cons.mp hu with rfl | hx
      · exact ha
      · exact minb _ hx

private theorem orderAux [DecidableEq V] (h : Acyclic d) (past left : List V)
    (distinct : left.Nodup) (disjoint : ∀ v ∈ left, v ∉ past)
    (cover : ∀ v, v ∈ past ∨ v ∈ left) :
    ∃ todo, Plan d past todo ∧ ∀ v, v ∈ past ∨ v ∈ todo := by
  by_cases hempty : left = []
  · subst left
    exact ⟨[], trivial, cover⟩
  obtain ⟨v,hv,first⟩ := minimal h left hempty
  have ready (u) (e : u ∈ d v) : u ∈ past :=
    (cover u).resolve_right fun hu => first u hu ⟨0, .snoc .nil e⟩
  have fresh (u) (hu : u ∈ left.erase v) : u ∉ v :: past := by
    intro he
    rcases List.mem_cons.mp he with rfl | hx
    · exact distinct.not_mem_erase hu
    · exact disjoint u (List.mem_of_mem_erase hu) hx
  have all (u) : u ∈ v :: past ∨ u ∈ left.erase v := by
    by_cases e : u = v
    · simp [e]
    · simpa [e, List.mem_erase_of_ne e] using cover u
  obtain ⟨todo, plan, done⟩ :=
    orderAux h (v :: past) (left.erase v) (distinct.erase v) fresh all
  refine ⟨v :: todo, ⟨disjoint _ hv, ready, plan⟩, fun u => ?_⟩
  rcases done u with hx | hx
  · rcases List.mem_cons.mp hx with he | hp
    · exact .inr (List.mem_cons.mpr (.inl he))
    · exact .inl hp
  · exact .inr (List.mem_cons_of_mem _ hx)
termination_by left.length
decreasing_by
  rw [List.length_erase_of_mem hv]
  have := List.length_pos_iff.mpr hempty
  omega

theorem schedule (fin : FiniteGraph V) (h : Acyclic d) :
    ∃ todo, Plan d [] todo ∧ ∀ v, v ∈ todo := by
  classical
  obtain ⟨xs,distinct,cover⟩ := fin
  obtain ⟨ys,hy,e⟩ := orderAux h [] xs distinct (by simp) (fun v => .inr (cover v))
  exact ⟨ys,hy,by simpa using e⟩

end TLCA12.Network
