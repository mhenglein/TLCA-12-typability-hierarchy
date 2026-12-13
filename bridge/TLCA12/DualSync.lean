import TLCA12.OffsetTrail

/-! Simultaneous schedules for arbitrary giving and taking words.
A shortest schedule on each dependent pair can be synchronized across
all pairs. The residual of a common extension has a simple projection. -/
namespace TLCA12.Offset.Dual
open Network Scheme

variable {V E X : Type} [DecidableEq X] {D : Alphabet X} {G : Diagram V E X}

def block (a b : X) (G : Diagram V E X) (s : V → List X) (e : E) :=
  watch a b (G.take e) ++ (s (G.src e)).drop (watch a b (G.give e)).length

def Matches (a b : X) (G : Diagram V E X) (s : V → List X) (e : E) :=
  Comparable (watch a b (G.give e)) (s (G.src e))

def Ready (a b : X) (G : Diagram V E X) (s : V → List X) (v : V) :=
  (s v = [] ∨ ∃ e ∈ G.slots v, s v = block a b G s e) ∧
    ∀ e ∈ G.slots v, Matches a b G s e ∧ block a b G s e <+: s v

def Projected (D : Alphabet X) (G : Diagram V E X) :=
  ∀ a b, D.dep a b → ∃ s, ∀ v, Ready a b G s v

omit [DecidableEq X] in
private theorem after_join {u v w t z : List X}
    (p : u ++ w = z) (q : v ++ t = z) (e : z = [] ∨ z = u ∨ z = v) :
    w = v.drop u.length := by
  rcases e with h|h|h
  · rw [h] at p q
    obtain ⟨_,rfl⟩ := List.append_eq_nil_iff.mp p
    obtain ⟨rfl,_⟩ := List.append_eq_nil_iff.mp q
    simp
  · rw [h] at p q
    have f : w = [] := by
      have a := congrArg List.length p
      simp at a
      exact a
    rw [f,← q]
    simp
  · rw [h] at p
    rw [← p]
    simp

theorem residual {u v : List X} (h : Compatible D u v) :
    ∃ w, (∃ t, Same D (u ++ w) (v ++ t)) ∧
      ∀ a b, D.dep a b → watch a b w = (watch a b v).drop (watch a b u).length := by
  have pair : ∀ x ∈ [u,v], ∀ y ∈ [u,v], Compatible D x y := by
    intro x hx y hy a b dep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx hy
    rcases hx with rfl|rfl <;> rcases hy with rfl|rfl
    · exact .inl (List.prefix_refl _)
    · exact h a b dep
    · exact (h a b dep).symm
    · exact .inl (List.prefix_refl _)
  obtain ⟨z,ext,rep⟩ := leastList pair
  obtain ⟨w,ew⟩ := ext u (by simp)
  obtain ⟨t,et⟩ := ext v (by simp)
  refine ⟨w,⟨t,.trans ew et.symm⟩,?_⟩
  intro a b dep
  have p := ew.watch_eq dep
  have q := et.watch_eq dep
  simp only [watch,List.filter_append] at p q
  apply after_join p q
  rcases rep a b dep with hz|⟨y,hy,eq⟩
  · exact .inl hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
  rcases hy with rfl|rfl
  · exact .inr (.inl eq)
  · exact .inr (.inr eq)

/-- The witnesses on distinct projections need no compatibility assumption. -/
theorem synchronize (fin : FiniteGraph V) (ac : Acyclic G.d)
    (h : Projected D G) : Schedulable D G := by
  classical
  let Inv (u : V) (x : List X) := ∀ a b, D.dep a b →
    ∀ t, (∀ v, Ready a b G t v) → watch a b x = t u
  apply bySteps fin ac (Inv := Inv)
  intro v s old
  have step (e : E) : ∃ w, e ∈ G.slots v →
      (∃ t, Same D (G.give e ++ w) (s (G.src e) ++ t)) ∧
      ∀ a b, D.dep a b →
        watch a b w = (watch a b (s (G.src e))).drop (watch a b (G.give e)).length := by
    by_cases he : e ∈ G.slots v
    · have ok : Compatible D (G.give e) (s (G.src e)) := by
        intro a b dep
        obtain ⟨t,ht⟩ := h a b dep
        rw [old e he a b dep t ht]
        exact ((ht v).2 e he).1
      obtain ⟨w,f⟩ := residual ok
      exact ⟨w,fun _ => f⟩
    · exact ⟨[],fun hy => False.elim (he hy)⟩
  let w := fun e => Classical.choose (step e)
  have hw := fun e => Classical.choose_spec (step e)
  let c (e : E) := G.take e ++ w e
  have showC (e) (he : e ∈ G.slots v) (a b : X) (dep : D.dep a b)
      (t) (ht : ∀ u, Ready a b G t u) : watch a b (c e) = block a b G t e := by
    have x : watch a b (w e) = (watch a b (s (G.src e))).drop
        (watch a b (G.give e)).length := (hw e he).2 a b dep
    rw [old e he a b dep t ht] at x
    unfold c block
    rw [show watch a b (G.take e ++ w e) = watch a b (G.take e) ++ watch a b (w e)
      from List.filter_append _ _, x]
  have pair : ∀ x ∈ (G.slots v).map c, ∀ y ∈ (G.slots v).map c, Compatible D x y := by
    intro x hx y hy a b dep
    obtain ⟨t,ht⟩ := h a b dep
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hx
    obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hy
    rw [showC e he a b dep t ht,showC f hf a b dep t ht]
    exact List.prefix_or_prefix_of_prefix ((ht v).2 e he).2 ((ht v).2 f hf).2
  obtain ⟨z,upper,least⟩ := leastList pair
  refine ⟨z,?_,?_⟩
  · intro a b dep t ht
    have le : watch a b z <+: t v := by
      rcases least a b dep with hz|⟨y,hy,eq⟩
      · rw [hz]
        exact List.nil_prefix
      obtain ⟨e,he,rfl⟩ := List.mem_map.mp hy
      rw [eq,showC e he a b dep t ht]
      exact ((ht v).2 e he).2
    have ge : t v <+: watch a b z := by
      rcases (ht v).1 with hv|⟨e,he,hv⟩
      · rw [hv]
        exact List.nil_prefix
      obtain ⟨x,hx⟩ := upper (c e) (List.mem_map_of_mem he)
      rw [hv,← showC e he a b dep t ht,← hx.watch_eq dep]
      simp only [watch,List.filter_append]
      exact List.prefix_append _ _
    have m := ge.length_le
    obtain ⟨x,hx⟩ := le
    rw [← hx,List.length_append] at m
    have empty : x = [] := List.length_eq_zero_iff.mp (by omega)
    rwa [empty,List.append_nil] at hx
  · intro e he
    obtain ⟨x,hx⟩ := upper (c e) (List.mem_map_of_mem he)
    obtain ⟨t,ht⟩ := (hw e he).1
    refine ⟨w e ++ x,t ++ x,?_,?_⟩
    · simpa only [c,List.append_assoc] using hx.symm
    · simpa only [w,List.append_assoc] using Same.post ht x

end TLCA12.Offset.Dual
