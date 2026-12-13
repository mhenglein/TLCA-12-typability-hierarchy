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

/-- Extend the schedule one vertex at a time, using an invariant
on earlier choices. Two different invariants are used below and in OffsetTrail. -/
def Next (D : Alphabet X) (G : Diagram V E X) (Inv : V → List X → Prop) :=
  ∀ (v : V) (s : V → List X), (∀ e ∈ G.slots v, Inv (G.src e) (s (G.src e))) →
    ∃ z, Inv v z ∧ ∀ e ∈ G.slots v, ∃ w y, Same D z (G.take e ++ w) ∧
      Same D (G.give e ++ w) (s (G.src e) ++ y)

private theorem accumulate {Inv : V → List X → Prop} (pick : Next D G Inv)
    (order : Plan G.d past todo) (seen : ∀ u ∈ past, Inv u (s u)) :
    ∃ t : V → List X, (∀ u ∈ past, t u = s u) ∧ ∀ v ∈ todo, Aligned D G t v := by
  classical
  induction todo generalizing past s with
  | nil => exact ⟨s,by simp,by simp⟩
  | cons v todo ih =>
    obtain ⟨fresh,ready,next⟩ := order
    have old (e) (he : e ∈ G.slots v) := ready _ (List.mem_map_of_mem he)
    obtain ⟨z,hz,links⟩ := pick v s
      (fun e he => seen _ (old e he))
    let f : V → List X := fun u => if u = v then z else s u
    have keep (u) (hu : u ∈ past) : f u = s u :=
      ite_eq_right (fun (e : u = v) => fresh (e ▸ hu))
    have cond (u) (hu : u ∈ v::past) : Inv u (f u) := by
      rcases List.mem_cons.mp hu with rfl | hp
      · simpa only [f,ite_true] using hz
      · rw [keep u hp]
        exact seen u hp
    obtain ⟨t,eq,done⟩ := ih (s := f) next cond
    have same (u) (hu : u ∈ past) := (eq u (List.mem_cons_of_mem v hu)).trans (keep u hu)
    refine ⟨t,same,?_⟩
    intro u hu
    rcases List.mem_cons.mp hu with rfl | later
    · intro e he
      have top : t u = z := (eq _ List.mem_cons_self).trans (ite_eq_left rfl)
      rw [top,same _ (old e he)]
      exact links e he
    · exact done u later

theorem bySteps (fin : FiniteGraph V) (acyclic : Acyclic G.d)
    {Inv : V → List X → Prop} (pick : Next D G Inv) : Schedulable D G := by
  obtain ⟨todo,plan,all⟩ := schedule fin acyclic
  obtain ⟨t,_,done⟩ := accumulate (s := fun _ => []) pick plan (by simp)
  exact ⟨t,fun v => done v (all v)⟩

theorem possible (fin : FiniteGraph V) (acyclic : Acyclic G.d) (joint : Joint D G) :
    Schedulable D G := by
  apply bySteps fin acyclic (Inv := fun _ => Product G.take)
  intro v s old
  obtain ⟨a,pa,all⟩ := gather joint (G.slots v) (s := s) old
  refine ⟨a,pa,?_⟩
  intro e he
  obtain ⟨y,hy⟩ := all e he
  refine ⟨_,G.give e ++ y,hy,?_⟩
  have flip := Product.swap joint.1 (.one e) (old e he)
  simpa only [List.append_assoc] using Same.post flip y

end TLCA12.Offset
