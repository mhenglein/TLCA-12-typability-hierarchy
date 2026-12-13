import TLCA12.CyclicLength

/-! A potential argument for the finite length alternative.
Increase just one violated coordinate. Its old uses become strict,
so the new justification rank cannot invalidate them. -/
namespace TLCA12.Offset.Cyclic
open Network

variable {V E X : Type} {G : Diagram V E X} {a b : E → Nat} {l t : V → Nat}

private def Link (G : Diagram V E X) (a b : E → Nat) (l t : V → Nat) (v : V) (e : E) :=
  l v + a e < l (G.src e) + b e ∨
    l v + a e = l (G.src e) + b e ∧ t (G.src e) < t v

private def Justified (G : Diagram V E X) (a b : E → Nat) (l t : V → Nat) :=
  ∀ v, l v = 0 ∨ ∃ e ∈ G.slots v, l v ≤ b e ∨ Link G a b l t v e

/-- In the absence of growth, remove one vertex at a time. Outside
the current list the lengths are already bounded by k. -/
private theorem potential (ng : ¬ Growing G a b) (h : Justified G a b l t)
    {B : Nat} (cap : ∀ i, b i ≤ B) (n : Nat) (xs : List V) (size : xs.length ≤ n)
    (k : Nat) (inside : ∀ u, u ∉ xs → l u ≤ k) : ∀ u, l u ≤ k + n * B := by
  classical
  induction n generalizing xs k with
  | zero =>
    have nil := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero size)
    intro u
    simpa using inside u (by simp [nil])
  | succ n ih =>
    by_cases emp : xs = []
    · exact fun u => Nat.le_trans (inside u (by simp [emp])) (Nat.le_add_right ..)
    have leaf : ∃ v ∈ xs, ∀ e ∈ G.slots v, Link G a b l t v e → G.src e ∉ xs := by
      apply Classical.byContradiction
      intro no
      apply ng
      refine ⟨l,t,fun u => u ∈ xs,?_,?_⟩
      · cases xs with
        | nil => contradiction
        | cons u _ => exact ⟨u,List.mem_cons_self⟩
      intro u hu
      apply Classical.byContradiction
      intro stop
      exact no ⟨u,hu,fun e he deal mem => stop ⟨e,he,mem,deal⟩⟩
    obtain ⟨v,hv,low⟩ := leaf
    have cheap : l v ≤ k+B := by
      rcases h v with z | ⟨e,he,free|link⟩
      · omega
      · exact Nat.le_trans (Nat.le_trans free (cap e)) (Nat.le_add_left ..)
      · have bound := inside _ (low e he link)
        have cost := cap e
        unfold Link at link
        omega
    have fewer : (xs.erase v).length ≤ n := by
      rw [List.length_erase_of_mem hv]
      omega
    have keep : ∀ u, u ∉ xs.erase v → l u ≤ k+B := by
      intro u miss
      by_cases eq : u = v
      · subst u; exact cheap
      · exact Nat.le_trans (inside u (fun m => miss ((List.mem_erase_of_ne eq).mpr m)))
          (Nat.le_add_right ..)
    intro u
    have lower := ih _ fewer _ keep u
    rw [Nat.succ_mul]
    omega

private theorem ceiling {Y : Type} (f : Y → Nat) (ys : List Y) :
    ∃ n, ∀ y ∈ ys, f y ≤ n := by
  induction ys with
  | nil => exact ⟨0,by simp⟩
  | cons y ys ih =>
    obtain ⟨n,h⟩ := ih
    exact ⟨max (f y) n,List.forall_mem_cons.mpr
      ⟨Nat.le_max_left ..,fun z hz => Nat.le_trans (h _ hz) (Nat.le_max_right ..)⟩⟩

private theorem maximum (P : Nat → Prop) (zero : P 0) (N : Nat)
    (cap : ∀ n, P n → n ≤ N) : ∃ n, P n ∧ ∀ m, P m → m ≤ n := by
  classical
  induction N with
  | zero => exact ⟨0,zero,cap⟩
  | succ N ih =>
    by_cases h : P (N+1)
    · exact ⟨_,h,cap⟩
    · apply ih
      intro m hm
      have le := cap m hm
      have ne : m ≠ N+1 := fun eq => h (eq ▸ hm)
      omega

private theorem sumBound (xs : List V) {B : Nat} (cap : ∀ u, l u ≤ B) :
    (xs.map l).sum ≤ xs.length * B := by
  induction xs with
  | nil => simp
  | cons v xs ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
    have le := cap v
    omega

private theorem strictSum {l r : V → Nat} {v : V} (lt : l v < r v) (weak : ∀ u, l u ≤ r u)
    (xs : List V) :
    (xs.map l).sum ≤ (xs.map r).sum ∧ (v ∈ xs → (xs.map l).sum < (xs.map r).sum) := by
  induction xs with
  | nil => simp
  | cons u xs ih =>
    simp only [List.map_cons,List.sum_cons,List.mem_cons]
    exact ⟨Nat.add_le_add (weak u) ih.1,fun m => m.elim
      (fun eq => Nat.add_lt_add_of_lt_of_le (eq ▸ lt) ih.1)
      (fun hv => Nat.add_lt_add_of_le_of_lt (weak u) (ih.2 hv))⟩

private theorem maximize (fin : FiniteGraph V) (ports : FiniteGraph E)
    (ng : ¬ Growing G a b) : ∃ l t, Justified G a b l t ∧
      ∀ r d, Justified G a b r d → (∀ u, l u ≤ r u) → ∀ u, r u ≤ l u := by
  obtain ⟨xs,nodup,all⟩ := fin
  obtain ⟨es,_,ports⟩ := ports
  obtain ⟨B,bound⟩ := ceiling b es
  let P (n : Nat) := ∃ l t, Justified G a b l t ∧ (xs.map l).sum = n
  have zero : P 0 := by
    refine ⟨fun _ => 0,fun _ => 0,fun _ => .inl rfl,?_⟩
    clear all nodup P
    induction xs with
    | nil => rfl
    | cons v vs ih => simp [ih]
  have cap (n : Nat) (hn : P n) : n ≤ xs.length * (0 + xs.length * B) := by
    obtain ⟨l,t,h,rfl⟩ := hn
    exact sumBound xs (potential ng h (fun e => bound _ (ports e)) _ xs (Nat.le_refl _) 0
      (fun v miss => False.elim (miss (all v))))
  obtain ⟨n,⟨l,t,h,eq⟩,mx⟩ := maximum P zero _ cap
  refine ⟨l,t,h,?_⟩
  intro r d ok weak u
  apply Nat.le_of_not_gt
  intro gt
  have best := mx _ ⟨r,d,ok,rfl⟩
  have larger := (strictSum gt weak xs).2 (all u)
  omega

/-- A violated inequality gives a strictly larger justified assignment.
No rank constraint survives at an old use of the increased coordinate. -/
private theorem stable (h : Justified G a b l t)
    (mx : ∀ r d, Justified G a b r d → (∀ u, l u ≤ r u) → ∀ u, r u ≤ l u) :
    Stable G a b l t := by
  classical
  have feasible (v) (e) (he : e ∈ G.slots v) : b e + (l (G.src e) - a e) ≤ l v := by
    apply Nat.le_of_not_gt
    intro improve
    let r (u) := if u = v then b e + (l (G.src e) - a e) else l u
    let d (u) := if u = v then t (G.src e) + 1 else t u
    have up : l v < r v := by simpa only [r,ite_eq_left rfl] using improve
    have weak (u) : l u ≤ r u := by
      by_cases eq : u = v
      · subst u; exact Nat.le_of_lt up
      · exact Nat.le_of_eq (ite_eq_right eq).symm
    have ok : Justified G a b r d := by
      intro u
      by_cases eq : u = v
      · subst u
        refine .inr ⟨e,he,?_⟩
        unfold Link
        by_cases loop : G.src e = v
        · rw [loop] at improve
          simp only [r,d,loop,ite_eq_left rfl]
          omega
        · simp only [r,d,ite_eq_left rfl,ite_eq_right loop]
          omega
      · rcases h u with z|⟨i,hi,old⟩
        · exact .inl ((ite_eq_right eq).trans z)
        refine .inr ⟨i,hi,?_⟩
        unfold Link at old ⊢
        by_cases src : G.src i = v
        · rw [src] at old ⊢
          rw [show r u = l u from ite_eq_right eq]
          omega
        · simpa only [r,d,ite_eq_right eq,ite_eq_right src] using old
    exact Nat.not_lt_of_le (mx r d ok weak v) up
  refine fun v => ⟨feasible v,?_⟩
  rcases h v with z|⟨e,he,reason⟩
  · exact .inl z
  refine .inr ⟨e,he,?_⟩
  have le := feasible v e he
  unfold Link at reason
  omega

theorem lengths (G : Diagram V E X) (a b : E → Nat) (fin : FiniteGraph V)
    (ports : FiniteGraph E) : (∃ l t, Stable G a b l t) ∨ Growing G a b := by
  classical
  by_cases yes : Growing G a b
  · exact .inr yes
  obtain ⟨l,t,h,mx⟩ := maximize fin ports yes
  exact .inl ⟨l,t,stable h mx⟩

end TLCA12.Offset.Cyclic
