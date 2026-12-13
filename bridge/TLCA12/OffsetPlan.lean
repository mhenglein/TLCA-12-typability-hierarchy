import TLCA12.Offset

/-! Simultaneously align all inputs of each consumer. -/
namespace TLCA12.Offset
open Network Scheme

variable {V E X : Type} {D : Alphabet X} {G : Diagram V E X}
  {past todo : List V} {s : V → List X}

/-- A continuation for the whole judgment, not one per slot.
The two witnesses may depend on the slot. -/
def Aligned (D : Alphabet X) (G : Diagram V E X) (s : V → List X) (v : V) :=
  ∀ e ∈ G.slots v, ∃ w z, Same D (s v) (G.take e ++ w) ∧
    Same D (G.give e ++ w) (s (G.src e) ++ z)

def Schedulable (D : Alphabet X) (G : Diagram V E X) :=
  ∃ s, ∀ v, Aligned D G s v

private theorem gather (joint : Joint D G) (es : List E)
    (old : ∀ e ∈ es, Product G.take (s (G.src e))) :
    ∃ a, Product G.take a ∧ ∀ e ∈ es, ∃ y, Same D a (G.take e ++ (s (G.src e) ++ y)) := by
  induction es with
  | nil => exact ⟨[],.nil,by simp⟩
  | cons e es ih =>
    obtain ⟨a,pa,all⟩ := ih (fun f hf => old f (List.mem_cons_of_mem _ hf))
    have block := Product.cat (Product.one (f := G.take) e) (old e List.mem_cons_self)
    refine ⟨_,.cat block pa,?_⟩
    intro f hf
    rcases List.mem_cons.mp hf with rfl | he
    · exact ⟨a,by rw [List.append_assoc]; exact .refl _⟩
    · obtain ⟨y,hy⟩ := all f he
      have flip := Product.swap joint.2 block pa
      refine ⟨y ++ (G.take e ++ s (G.src e)),Same.trans flip ?_⟩
      simpa only [List.append_assoc] using Same.post hy (G.take e ++ s (G.src e))

private theorem extend (joint : Joint D G) (plan : Plan G.d past todo)
    (old : ∀ u ∈ past, Product G.take (s u)) :
    ∃ t : V → List X, (∀ u ∈ past, t u = s u) ∧ ∀ v ∈ todo, Aligned D G t v := by
  classical
  induction todo generalizing past s with
  | nil => exact ⟨s,by simp,by simp⟩
  | cons v todo ih =>
    obtain ⟨fresh,ready,next⟩ := plan
    have prior (e) (he : e ∈ G.slots v) := ready (G.src e) (List.mem_map_of_mem he)
    obtain ⟨a,pa,all⟩ := gather joint (G.slots v) (s := s)
      (fun e he => old _ (prior e he))
    let f : V → List X := fun u => if u = v then a else s u
    have keep (u) (hu : u ∈ past) : f u = s u :=
      ite_eq_right (fun (e : u = v) => fresh (e ▸ hu))
    have cond (u) (hu : u ∈ v::past) : Product G.take (f u) := by
      rcases List.mem_cons.mp hu with rfl | hp
      · simpa only [f,ite_true] using pa
      · rw [keep u hp]
        exact old u hp
    obtain ⟨t,eq,done⟩ := ih (s := f) next cond
    have same (u) (hu : u ∈ past) := (eq u (List.mem_cons_of_mem v hu)).trans (keep u hu)
    refine ⟨t,same,?_⟩
    intro u hu
    rcases List.mem_cons.mp hu with rfl | later
    · intro e he
      obtain ⟨y,hy⟩ := all e he
      have top : t u = a := (eq _ List.mem_cons_self).trans (ite_eq_left rfl)
      rw [top,same _ (prior e he)]
      refine ⟨_,G.give e ++ y,hy,?_⟩
      have flip := Product.swap joint.1 (.one e) (old _ (prior e he))
      simpa only [List.append_assoc] using Same.post flip y
    · exact done u later

theorem possible (fin : FiniteGraph V) (acyclic : Acyclic G.d) (joint : Joint D G) :
    Schedulable D G := by
  obtain ⟨todo,plan,all⟩ := schedule fin acyclic
  obtain ⟨t,_,done⟩ := extend (s := fun _ => []) joint plan (by simp)
  exact ⟨t,fun v => done v (all v)⟩

end TLCA12.Offset
