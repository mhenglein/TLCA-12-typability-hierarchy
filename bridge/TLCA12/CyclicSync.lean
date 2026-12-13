import TLCA12.Dual

/-! Synchronizing cyclic diagrams. An approved word on one projection
may be justified by an edge even when the supplier has higher rank,
provided the receiving word alone suffices. Only residual dependencies
have to decrease. -/
namespace TLCA12.Offset.Cyclic
open Network Scheme Dual

variable {V E X : Type} [DecidableEq X] {D : Alphabet X}
  {G : Diagram V E X} {a b : X} {s : V → List X} {t : V → Nat}

def Grounded (a b : X) (G : Diagram V E X) (s : V → List X) (t : V → Nat) (v : V) :=
  s v = [] ∨ ∃ e ∈ G.slots v, s v = watch a b (G.take e) ∨
    (t (G.src e) < t v ∧ Matches a b G s e ∧ s v = block a b G s e)

def Solved (a b : X) (G : Diagram V E X) (s : V → List X) (t : V → Nat) :=
  ∀ v, Grounded a b G s t v ∧
    ∀ e ∈ G.slots v, Matches a b G s e ∧ block a b G s e <+: s v

def Complete (D : Alphabet X) (G : Diagram V E X) :=
  ∀ a b, D.dep a b → ∃ s t, Solved a b G s t

omit [DecidableEq X] in
theorem dropMono {u v : List X} (h : u <+: v) (n : Nat) :
    u.drop n <+: v.drop n := by
  obtain ⟨w,rfl⟩ := h
  by_cases le : n ≤ u.length
  · exact ⟨w,(List.drop_append_of_le_length le).symm⟩
  · rw [List.drop_eq_nil_of_le (by omega)]
    exact List.nil_prefix

omit [DecidableEq X] in
theorem comparableLeft {u v w : List X} (h : Comparable u v)
    (p : w <+: v) : Comparable u w := by
  rcases h with hu|hu
  · exact List.prefix_or_prefix_of_prefix hu p
  · exact .inr (p.trans hu)

/-- A trace prefix can be checked independently on the dependent pairs. -/
theorem divides {p q : List X}
    (h : ∀ a b, D.dep a b → watch a b p <+: watch a b q) :
    ∃ z, Same D q (p ++ z) := by
  have comp : Compatible D q p := fun a b dep => .inr (h a b dep)
  obtain ⟨w,⟨z,eq⟩,rw'⟩ := residual comp
  suffices w = [] by exact ⟨z,by simpa [this] using eq⟩
  cases w with
  | nil => rfl
  | cons c w =>
    have empty := rw' c c (D.same c)
    rw [List.drop_eq_nil_of_le (h c c (D.same c)).length_le] at empty
    simp [watch] at empty

def Below (D : Alphabet X) (G : Diagram V E X) (z : V → List X) :=
  ∀ a b, D.dep a b → ∀ s t, Solved a b G s t → ∀ v, watch a b (z v) <+: s v

def Lifts (D : Alphabet X) (G : Diagram V E X) (z y : V → List X) :=
  ∀ v e, e ∈ G.slots v → ∃ w r, Same D (y v) (G.take e ++ w) ∧
    Same D (G.give e ++ w) (z (G.src e) ++ r)

private theorem step (all : Complete D G) {z : V → List X} (lo : Below D G z) :
    ∃ y, Below D G y ∧ Lifts D G z y := by
  classical
  have atV (v : V) : ∃ y : List X,
      (∀ a b, D.dep a b → ∀ s t, Solved a b G s t → watch a b y <+: s v) ∧
      ∀ e ∈ G.slots v, ∃ w r, Same D y (G.take e ++ w) ∧
        Same D (G.give e ++ w) (z (G.src e) ++ r) := by
    have choose (e : E) : ∃ w, e ∈ G.slots v →
        (∃ r, Same D (G.give e ++ w) (z (G.src e) ++ r)) ∧
        ∀ a b, D.dep a b → ∀ s t, Solved a b G s t →
          watch a b (G.take e ++ w) <+: s v := by
      by_cases he : e ∈ G.slots v
      · have compatible : Compatible D (G.give e) (z (G.src e)) := by
          intro a b dep
          obtain ⟨s,t,h⟩ := all a b dep
          exact comparableLeft ((h v).2 e he).1 (lo a b dep s t h _)
        obtain ⟨w,eq,rem⟩ := residual compatible
        refine ⟨w,fun _ => ⟨eq,?_⟩⟩
        intro a b dep s t h
        apply List.IsPrefix.trans _ ((h v).2 e he).2
        unfold block
        rw [show watch a b (G.take e ++ w) = watch a b (G.take e) ++ watch a b w
          from List.filter_append _ _, rem a b dep]
        obtain ⟨q,hq⟩ := dropMono (lo a b dep s t h (G.src e)) (watch a b (G.give e)).length
        exact ⟨q,by rw [List.append_assoc,hq]⟩
      · exact ⟨[],fun f => False.elim (he f)⟩
    let w := fun e => Classical.choose (choose e)
    let c (e) := G.take e ++ w e
    have specs := fun e => Classical.choose_spec (choose e)
    have pair : ∀ x ∈ (G.slots v).map c, ∀ y ∈ (G.slots v).map c, Compatible D x y := by
      intro x hx y hy a b dep
      obtain ⟨s,t,h⟩ := all a b dep
      obtain ⟨e,he,rfl⟩ := List.mem_map.mp hx
      obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hy
      exact List.prefix_or_prefix_of_prefix ((specs e he).2 a b dep s t h)
        ((specs f hf).2 a b dep s t h)
    obtain ⟨y,ext,rep⟩ := leastList pair
    refine ⟨y,?_,?_⟩
    · intro a b dep s t h
      rcases rep a b dep with emp|⟨p,hp,eq⟩
      · rw [emp]
        exact List.nil_prefix
      obtain ⟨e,he,rfl⟩ := List.mem_map.mp hp
      rw [eq]
      exact (specs e he).2 a b dep s t h
    · intro e he
      obtain ⟨r,hr⟩ := (specs e he).1
      obtain ⟨q,hq⟩ := ext (c e) (List.mem_map_of_mem he)
      exact ⟨w e ++ q,r ++ q,by simpa [c] using hq.symm,by simpa using hr.post q⟩
  exact ⟨fun v => Classical.choose (atV v),
    fun a b dep s t h v => (Classical.choose_spec (atV v)).1 a b dep s t h,
    fun v => (Classical.choose_spec (atV v)).2⟩

/-- The lower bound transmitted by one transition, on one projection. -/
private theorem advances {z y : V → List X} (p : Lifts D G z y)
    (dep : D.dep a b) {v : V} {e : E} (he : e ∈ G.slots v) :
    watch a b (G.take e) ++
      (watch a b (z (G.src e))).drop (watch a b (G.give e)).length <+: watch a b (y v) := by
  obtain ⟨w,r,hw,hr⟩ := p v e he
  have l := hw.watch_eq dep
  have g := hr.watch_eq dep
  simp only [watch,List.filter_append] at l g
  have sub : watch a b (z (G.src e)) <+: watch a b (G.give e) ++ watch a b w :=
    ⟨watch a b r,g.symm⟩
  have cut := dropMono sub (watch a b (G.give e)).length
  rw [List.drop_left] at cut
  obtain ⟨q,hq⟩ := cut
  exact ⟨q,by rw [List.append_assoc,hq]; exact l.symm⟩

/-- Counting the vertices of lower or equal rank gives a bound on
the number of rounds that works for every projection at once. -/
private def Reached (D : Alphabet X) (G : Diagram V E X) (n : Nat) (z : V → List X) :=
  ∀ a b, D.dep a b → ∀ s t, Solved a b G s t → ∀ (v : V) (xs : List V),
    xs.length ≤ n → (∀ u, t u ≤ t v → u ∈ xs) → s v <+: watch a b (z v)

private theorem rounds (all : Complete D G) (n : Nat) :
    ∃ z, Below D G z ∧ Reached D G n z := by
  classical
  induction n with
  | zero =>
    refine ⟨fun _ => [],fun _ _ _ _ _ _ _ => List.nil_prefix,?_⟩
    intro a b _ s t _ v xs le cover
    have pos := List.length_pos_of_mem (cover v (Nat.le_refl _))
    omega
  | succ n ih =>
    obtain ⟨z,lo,ready⟩ := ih
    obtain ⟨y,bound,h⟩ := step all lo
    refine ⟨y,bound,?_⟩
    intro a b dep s t ok v xs size cover
    rcases (ok v).1 with hv|⟨e,he,base|⟨earlier,_,path⟩⟩
    · rw [hv]
      exact List.nil_prefix
    · rw [base]
      exact (List.prefix_append ..).trans (advances h dep he)
    · have small : (xs.erase v).length ≤ n := by
        rw [List.length_erase_of_mem (cover v (Nat.le_refl _))]
        omega
      have keep : ∀ u, t u ≤ t (G.src e) → u ∈ xs.erase v := by
        intro u le
        have lt := Nat.lt_of_le_of_lt le earlier
        have ne : u ≠ v := fun f => (Nat.lt_irrefl _ (f ▸ lt : t v < t v))
        exact (List.mem_erase_of_ne ne).mpr (cover _ (Nat.le_of_lt lt))
      have lb := ready a b dep s t ok _ _ small keep
      rw [path]
      apply List.IsPrefix.trans _ (advances h dep he)
      obtain ⟨q,hq⟩ := dropMono lb (watch a b (G.give e)).length
      exact ⟨q,by unfold block; rw [List.append_assoc,hq]⟩

theorem alignedBelow (fin : FiniteGraph V) (all : Complete D G) :
    ∃ z, Below D G z ∧ ∀ v, Aligned D G z v := by
  obtain ⟨xs,_,cover⟩ := fin
  obtain ⟨z,lo,ready⟩ := rounds all xs.length
  obtain ⟨y,bound,h⟩ := step all lo
  refine ⟨z,lo,?_⟩
  intro v e he
  have sufficesAt : ∀ a b, D.dep a b → watch a b (y v) <+: watch a b (z v) := by
    intro a b dep
    obtain ⟨s,t,ok⟩ := all a b dep
    exact (bound a b dep s t ok v).trans
      (ready a b dep s t ok v xs (Nat.le_refl _) (fun u _ => cover u))
  obtain ⟨q,eq⟩ := divides sufficesAt
  obtain ⟨w,r,hw,hr⟩ := h v e he
  exact ⟨w ++ q,r ++ q,by simpa using eq.trans (hw.post q),by simpa using hr.post q⟩

theorem synchronize (fin : FiniteGraph V) (all : Complete D G) : Schedulable D G := by
  obtain ⟨z,_,ok⟩ := alignedBelow fin all
  exact ⟨z,ok⟩

theorem projected {z : V → List X} (ok : ∀ v, Aligned D G z v) (dep : D.dep a b)
    (v : V) (e : E) (he : e ∈ G.slots v) :
    Matches a b G (fun u => watch a b (z u)) e ∧
      block a b G (fun u => watch a b (z u)) e <+: watch a b (z v) := by
  refine ⟨?_,advances (z := z) (y := z) ok dep he⟩
  obtain ⟨w,r,_,hr⟩ := ok v e he
  have eq := hr.watch_eq dep
  simp only [watch,List.filter_append] at eq
  exact List.prefix_or_prefix_of_prefix (List.prefix_append (watch a b (G.give e))
    (watch a b w)) ⟨watch a b r,eq.symm⟩

end TLCA12.Offset.Cyclic
