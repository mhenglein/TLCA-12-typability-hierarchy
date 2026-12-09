import FrontierResearch.Lowering.SelectedBranch

/-! A non-erasing β-step preserves free variables and can only increase
their multiplicities. -/
namespace FrontierResearch.Lowering.RelevantSupport

open Problem5 Subject SingleRedex NonErasingControl FixedOperator

private def extend (v : Nat → Nat) (x : Nat) : Nat → Nat
  | 0 => x
  | i+1 => v i

/-- Count all free occurrences with the given multiplicities. -/
def weight (v : Nat → Nat) : Term → Nat
  | .var i => v i
  | .app f t => weight v f + weight v t
  | .lam b => weight (extend v 0) b

private def unitAt (i j : Nat) := if i = j then 1 else 0

private theorem weight_unit (m : Term) (i : Nat) : weight (unitAt i) m = occurrences i m := by
  induction m generalizing i with
  | var => rfl
  | app f t hf ht => simp [weight, occurrences, hf, ht]
  | lam b ih =>
    change weight _ b = occurrences (i+1) b
    rw [← ih]
    congr 1
    funext j
    cases j <;> simp [extend, unitAt]

private theorem used_iff (m : Term) (i : Nat) : uses i m = true ↔ 0 < occurrences i m := by
  induction m generalizing i with
  | var j =>
    by_cases e : i = j
    · subst j; simp [uses, occurrences]
    · simp [uses, occurrences, e, Ne.symm e]
  | lam b ih => exact ih (i+1)
  | app f u hf hu => simp only [uses, Bool.or_eq_true, occurrences, hf, hu]; omega

private theorem weight_zero (m : Term) : weight (fun _ => 0) m = 0 := by
  induction m with
  | var => rfl
  | app f t hf ht => simp [weight, hf, ht]
  | lam b ih =>
    have eq : extend (fun _ => 0) 0 = (fun _ => 0) := by funext i; cases i <;> rfl
    simpa only [weight, eq] using ih

private theorem weight_add (m : Term) (l r : Nat → Nat) :
    weight (fun i => l i + r i) m = weight l m + weight r m := by
  induction m generalizing l r with
  | var => rfl
  | app f t hf ht => simp only [weight, hf, ht]; omega
  | lam b ih =>
    change weight (extend _ 0) b = weight (extend l 0) b + weight (extend r 0) b
    rw [← ih]
    congr 1
    funext i
    cases i <;> rfl

private theorem weight_scale (m : Term) (v : Nat → Nat) (k : Nat) :
    weight (fun i => k * v i) m = k * weight v m := by
  induction m generalizing v with
  | var => rfl
  | app f u hf hu => simp [weight, hf, hu, Nat.mul_add]
  | lam b ih =>
    change weight (extend _ 0) b = k * weight (extend v 0) b
    rw [← ih]
    congr 1
    funext i
    cases i <;> simp [extend]

private theorem weight_rename (m : Term) (r : Nat → Nat) (v : Nat → Nat) :
    weight v (Subject.rename r m) = weight (fun i => v (r i)) m := by
  induction m generalizing r v with
  | var => rfl
  | app f t hf ht => simp [Subject.rename, weight, hf, ht]
  | lam b ih =>
    simp only [Subject.rename, weight, ih]
    congr 1
    funext i
    cases i <;> rfl

private theorem weight_subst (m : Term) (s : Nat → Term) (v : Nat → Nat) :
    weight v (Subject.subst s m) = weight (fun i => weight v (s i)) m := by
  induction m generalizing s v with
  | var => rfl
  | app f t hf ht => simp [Subject.subst, weight, hf, ht]
  | lam b ih =>
    simp only [Subject.subst, weight, ih]
    congr 1
    funext i
    cases i with
    | zero => rfl
    | succ i => exact weight_rename _ _ _

private theorem relevant_rename (m : Term) (ne : nonErasing m = true) (r : Nat → Nat) :
    nonErasing (Subject.rename r m) = true := by
  induction m generalizing r with
  | var => rfl
  | app f u hf hu =>
    simp only [Subject.rename, nonErasing, Bool.and_eq_true] at ne ⊢
    exact ⟨hf ne.1 r,hu ne.2 r⟩
  | lam b ih =>
    simp only [Subject.rename, nonErasing, Bool.and_eq_true] at ne ⊢
    refine ⟨?_,ih ne.2 _⟩
    rw [used_iff, ← weight_unit, weight_rename]
    have env : (fun i => unitAt 0 (upRen r i)) = unitAt 0 := by
      funext i
      cases i <;> rfl
    rw [env, weight_unit, ← used_iff]
    exact ne.1

private theorem relevant_subst (m : Term) (ne : nonErasing m = true)
    (s : Nat → Term) (good : ∀ i, nonErasing (s i) = true) :
    nonErasing (Subject.subst s m) = true := by
  induction m generalizing s with
  | var i => exact good i
  | app f u hf hu =>
    simp only [Subject.subst, nonErasing, Bool.and_eq_true] at ne ⊢
    exact ⟨hf ne.1 s good,hu ne.2 s good⟩
  | lam b ih =>
    simp only [Subject.subst, nonErasing, Bool.and_eq_true] at ne ⊢
    constructor
    · rw [used_iff, ← weight_unit, weight_subst]
      have env : (fun i => weight (unitAt 0) (Subject.lift s i)) = unitAt 0 := by
        funext i
        cases i with
        | zero => rfl
        | succ i => exact (weight_rename _ _ _).trans (weight_zero _)
      rw [env, weight_unit, ← used_iff]
      exact ne.1
    · apply ih ne.2
      rintro (_ | i)
      · rfl
      · exact relevant_rename _ (good i) _

/-- Substituting an argument makes one copy for each occurrence of its binder. -/
theorem weight_inst (b t : Term) (v : Nat → Nat) :
    weight v (Subject.inst b t) = weight v (.lam b) + weight v t * occurrences 0 b := by
  have env : (fun i => weight v (one t i)) =
      (fun i => extend v 0 i + weight v t * unitAt 0 i) := by
    funext i
    cases i <;> simp [one, extend, unitAt, weight]
  rw [Subject.inst, weight_subst, env, weight_add, weight_scale, weight_unit]
  rfl

private abbrev Counts (m n : Term) := ∀ v, weight v m ≤ weight v n ∧ (weight v m = 0 ↔ weight v n = 0)

private theorem step (h : Step m n) (ne : nonErasing m = true) :
    nonErasing n = true ∧ Counts m n := by
  induction h with
  | beta b t =>
    simp only [nonErasing, Bool.and_eq_true] at ne
    refine ⟨relevant_subst _ ne.1.2 _ ?_,?_⟩
    · rintro (_ | i)
      · exact ne.2
      · rfl
    · intro v
      have one := (used_iff b 0).mp ne.1.1
      have mul := Nat.mul_le_mul_left (weight v t) one
      rw [Nat.mul_one] at mul
      rw [weight_inst]
      change _ + _ ≤ _ ∧ (_ + _ = 0 ↔ _)
      constructor
      · exact Nat.add_le_add_left mul _
      · simp [Nat.add_eq_zero_iff, Nat.mul_eq_zero, Nat.ne_of_gt one]
  | lam h ih =>
    simp only [nonErasing, Bool.and_eq_true] at ne ⊢
    obtain ⟨rest,eq⟩ := ih ne.2
    refine ⟨⟨?_,rest⟩,fun v => eq (extend v 0)⟩
    rw [used_iff, ← weight_unit]
    exact Nat.lt_of_lt_of_le (by rw [weight_unit, ← used_iff]; exact ne.1) (eq _).1
  | left h ih =>
    simp only [nonErasing, Bool.and_eq_true] at ne ⊢
    obtain ⟨rest,eq⟩ := ih ne.1
    refine ⟨⟨rest,ne.2⟩,fun v => ?_⟩
    have p := eq v
    simp only [weight]
    omega
  | right h ih =>
    simp only [nonErasing, Bool.and_eq_true] at ne ⊢
    obtain ⟨rest,eq⟩ := ih ne.2
    refine ⟨⟨ne.1,rest⟩,fun v => ?_⟩
    have p := eq v
    simp only [weight]
    omega

/-- Every reduct of a non-erasing term uses every binder. Free variables
are preserved, and the number of occurrences of each can only increase. -/
theorem support_steps (h : Steps m n) (ne : nonErasing m = true) :
    nonErasing n = true ∧ ∀ i, occurrences i m ≤ occurrences i n ∧
      (occurrences i m = 0 ↔ occurrences i n = 0) := by
  induction h with
  | refl => exact ⟨ne, fun _ => ⟨Nat.le_refl _, Iff.rfl⟩⟩
  | cons first _ ih =>
    obtain ⟨nr,eq⟩ := step first ne
    obtain ⟨nn,final⟩ := ih nr
    refine ⟨nn,fun i => ?_⟩
    obtain ⟨le,zero⟩ := eq (unitAt i)
    simp only [weight_unit] at le zero
    exact ⟨Nat.le_trans le (final i).1,zero.trans (final i).2⟩

/-- A non-erasing computation reducing to a variable already used exactly
that variable, exactly once, before any reduction took place. -/
theorem reaches_var (h : Steps m (.var i)) (ne : nonErasing m = true) :
    occurrences i m = 1 ∧ ∀ j, j ≠ i → occurrences j m = 0 := by
  have all := (support_steps h ne).2
  obtain ⟨le,zero⟩ := all i
  have one : occurrences i (.var i) = 1 := by simp [occurrences]
  rw [one] at le zero
  have pos : occurrences i m ≠ 0 := fun z => Nat.one_ne_zero (zero.mp z)
  refine ⟨by omega,fun j other => (all j).2.mpr (by simp [occurrences, other])⟩

/-- In particular, replacing the erasing K in the one-use construction
with a non-erasing term that reduces to K is impossible. -/
theorem no_projection_reduct (ne : nonErasing m = true) :
    ¬ Steps m Term.kestrel := by
  intro path
  have bad := (support_steps path ne).1
  contradiction

/-- Given a source judgment at A and a finite normalization, the entire
original non-erasing term contains x once and contains no other free variable. -/
theorem atomic_counts (h : Omega.HasType Splice.D Splice.G m Splice.X)
    (ne : nonErasing m = true) (path : Subject.Steps m n) (hn : redexes n = 0) :
    occurrences 1 m = 1 ∧ ∀ j, j ≠ 1 → occurrences j m = 0 := by
  have wf : ∀ a ∈ Splice.G, Omega.HasKind Splice.D a .star := by
    intro a mem
    simp only [Splice.G, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl <;> exact .var rfl
  have typed := SpliceOmega.typing_steps h wf path
  obtain rfl := SelectedBranch.normal_is_x typed hn
  exact reaches_var path ne

/-- Give one free index weight k and every other index weight zero. -/
theorem weight_at (m : Term) (i k : Nat) :
    weight (fun j => if i = j then k else 0) m = k * occurrences i m := by
  have h : (fun j => if i = j then k else 0) = fun j => k * unitAt i j := by
    funext j
    by_cases e : i = j <;> simp [unitAt, e]
  rw [h, weight_scale, weight_unit]

/-- Lifting a renaming or substitution beneath a lambda protects its binder. -/
theorem occurrences_upRen (b : Term) (r : Nat → Nat) :
    occurrences 0 (Subject.rename (upRen r) b) = occurrences 0 b := by
  rw [← weight_unit, weight_rename]
  have env : (fun i => unitAt 0 (upRen r i)) = unitAt 0 := by
    funext i
    cases i <;> rfl
  rw [env, weight_unit]

theorem occurrences_lift (b : Term) (s : Nat → Term) :
    occurrences 0 (Subject.subst (Subject.lift s) b) = occurrences 0 b := by
  rw [← weight_unit, weight_subst]
  have env : (fun i => weight (unitAt 0) (Subject.lift s i)) = unitAt 0 := by
    funext i
    cases i with
    | zero => rfl
    | succ i => exact (weight_rename _ _ _).trans (weight_zero _)
  rw [env, weight_unit]

theorem occurrences_inst (b u : Term) (i : Nat) :
    occurrences i (Subject.inst b u) = occurrences (i+1) b + occurrences i u * occurrences 0 b := by
  simpa only [weight_unit, occurrences] using weight_inst b u (unitAt i)

end FrontierResearch.Lowering.RelevantSupport
