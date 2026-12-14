import TLCA12.SpanTestReach

/-! Pick a recurring label and a visit of least natural cost. -/
namespace TLCA12.Offset.SpanTest.Tree

variable {X Y Z : Type}

def Often (P : Nat → Prop) := ∀ n, ∃ i, n ≤ i ∧ P i

theorem recurring (xs : List X) (P : X → Nat → Prop)
    (h : Often (fun i => ∃ x ∈ xs, P x i)) :
    ∃ x, Often (P x) := by
  induction xs with
  | nil =>
    obtain ⟨_,_,x,e,_⟩ := h 0
    cases e
  | cons x xs ih =>
    by_cases a : Often (P x)
    · exact ⟨x,a⟩
    apply ih
    obtain ⟨n,b⟩ := Classical.not_forall.mp a
    intro k
    obtain ⟨i,hi,y,e,f⟩ := h (n+k)
    rcases List.mem_cons.mp e with rfl|e
    · exact (b ⟨i,by omega,f⟩).elim
    · exact ⟨i,by omega,y,e,f⟩

theorem leastCost (P : Nat → Prop) {n : Nat} (h : P n) :
    ∃ m, P m ∧ ∀ k, P k → m ≤ k := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases a : ∃ k, k < n ∧ P k
    · obtain ⟨k,hk,u⟩ := a
      exact ih k hk u
    · exact ⟨n,h,fun k u => Nat.le_of_not_gt (fun v => a ⟨k,v,u⟩)⟩

theorem revisit (xs : List X) (P : X → Nat → Nat → Prop)
    (h : ∀ i, ∃ x ∈ xs, ∃ n, P x i n) :
    ∃ x i j n a, i < j ∧ P x i n ∧ P x j (n+a) := by
  obtain ⟨x,f⟩ := recurring xs (fun x i => ∃ n, P x i n)
    (fun i => ⟨i,Nat.le_refl _,h i⟩)
  obtain ⟨l,_,m,hl⟩ := f 0
  obtain ⟨n,⟨i,u⟩,b⟩ := leastCost (fun n => ∃ i, P x i n) (n := m) ⟨l,hl⟩
  obtain ⟨j,ij,k,v⟩ := f (i+1)
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le (b k ⟨j,v⟩)
  exact ⟨x,i,j,n,a,ij,u,v⟩

def marks (xs : List X) (p : Path) : List (X × Path) :=
  xs.flatMap fun x => (List.range (p.length+1)).map fun n => (x,p.take n)

theorem marked {x : X} {xs : List X} (hx : x ∈ xs) {p q : Path} (hq : q <+: p) :
    (x,q) ∈ marks xs p := by
  obtain ⟨r,rfl⟩ := hq
  apply List.mem_flatMap.mpr
  refine ⟨x,hx,List.mem_map.mpr ⟨q.length,List.mem_range.mpr ?_,?_⟩⟩
  · rw [List.length_append]; omega
  · simp

end TLCA12.Offset.SpanTest.Tree
