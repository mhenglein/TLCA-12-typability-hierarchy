import FrontierResearch.Lowering.SpliceFirst
import FrontierResearch.Lowering.SpliceOmega
import FrontierResearch.Lowering.AtomicNormal

/-! What happens to the application of the first argument of the projection. -/
namespace FrontierResearch.Lowering.SelectedBranch

open Problem5 Problem5.Omega Splice SingleRedex ObserverVariable

private theorem atoms : AtomicNormal.AtomicTail 0 G := by
  intro i a _ look
  have mem := List.mem_of_getElem? look
  simp only [G, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl <;> exact ⟨_, .refl⟩

private theorem cannot_apply (f : Term) :
    (AtomicNormal.flexible 0 f && AtomicNormal.check 0 f) = false := by
  induction f with
  | var i => simp [AtomicNormal.flexible]
  | lam => rfl
  | app f v ih _ =>
    change (true && ((AtomicNormal.flexible 0 f && AtomicNormal.check 0 f) && AtomicNormal.check 0 v)) = false
    rw [ih]
    rfl

/-- The only normal inhabitant of A in y:B, x:A is the variable x. -/
theorem normal_is_x (h : HasType D G m X) (hn : redexes m = 0) : m = .var 1 := by
  cases m with
  | var i =>
    cases i with
    | zero =>
      obtain ⟨_,reach⟩ := NormalSpine.atomic_head h (.var (i := 0)) rfl (Conv.refl (a := Y))
      have bad : Y = X := reach.exact_type .var .var
      cases bad
    | succ i =>
      have b := source_scope h
      change i+2 ≤ 2 at b
      have : i = 0 := by omega
      subst i
      rfl
  | lam body =>
    obtain ⟨_,_,_,_,impossible,_⟩ := NormalInversion.ordinary_lambda h .var
    cases impossible
  | app f v =>
    have pass := AtomicNormal.source_check h hn atoms
    simp only [AtomicNormal.check, cannot_apply, Bool.false_and] at pass
    contradiction

private theorem tail_count (f v : Term) (vs : List Term) (norm : ∀ t ∈ vs, redexes t = 0) :
    redexes (apps (.app f v) vs) = redexes (.app f v) := by
  induction vs generalizing f v with
  | nil => rfl
  | cons z zs ih =>
    change redexes (apps (.app (.app f v) z) zs) = _
    rw [ih _ _ (by intro t mem; exact norm t (by simp [mem]))]
    change 0 + redexes (.app f v) + redexes z = _
    rw [norm z (by simp), Nat.zero_add, Nat.add_zero]

private theorem app_not_var (f v : Term) (vs : List Term) : apps (.app f v) vs ≠ .var i := by
  induction vs generalizing f v with
  | nil => intro eq; cases eq
  | cons z zs ih => exact ih _ _

/-- With at least one trailing argument, a normal selected head has to be a
lambda. The spliced computation contains exactly one syntactic redex, at
the application to the first trailing argument. -/
theorem one_redex (h : HasType D G (apps s (v :: vs)) X) (hs : redexes s = 0)
    (hv : ∀ z ∈ v :: vs, redexes z = 0) :
    (∃ body, s = .lam body) ∧ redexes (apps s (v :: vs)) = 1 := by
  have count : redexes (apps s (v :: vs)) = redexes (.app s v) :=
    tail_count s v vs (by intro t mem; exact hv t (by simp [mem]))
  have zv := hv v (by simp)
  have pos : redexes (apps s (v :: vs)) ≠ 0 := by
    intro zero
    exact app_not_var s v vs (normal_is_x h zero)
  rw [count] at pos ⊢
  cases s with
  | var i =>
    change 0 + 0 + redexes v ≠ 0 at pos
    omega
  | app f z =>
    change 0 + redexes (.app f z) + redexes v ≠ 0 at pos
    omega
  | lam b =>
    refine ⟨⟨b,rfl⟩,?_⟩
    change 1 + redexes (.lam b) + redexes v = 1
    omega

/-- Under a source typing, the normal discarded component always lowers.
Only the exact typing of the selected computation remains. -/
theorem lower_iff (sc : Scoped s t vs) (nt : redexes t = 0)
    (src : HasType [] [] (Splice.operator s t vs) (.arr W W)) :
    F1.HasType [] [] (Splice.operator s t vs) (.arr W W) ↔
    F1.HasType D G (apps s vs) X := by
  obtain ⟨_,⟨a,ht⟩⟩ := (SpliceOmega.omega_iff sc).mp src
  exact ⟨fun h => ((SpliceFirst.first_iff sc).mp h).1, fun h =>
    (SpliceFirst.first_iff sc).mpr ⟨h, AtomicNormal.discarded ht nt⟩⟩

/-- With no trailing arguments, every normal admitted pair retains the
exact W→W typing. Its first component must literally be x. -/
theorem no_trailing (sc : Scoped s t []) (ns : redexes s = 0) (nt : redexes t = 0)
    (src : HasType [] [] (Splice.operator s t []) (.arr W W)) :
    s = .var 1 ∧ F1.HasType [] [] (Splice.operator s t []) (.arr W W) := by
  obtain ⟨hs,_⟩ := (SpliceOmega.omega_iff sc).mp src
  have eq : s = .var 1 := normal_is_x hs ns
  refine ⟨eq,(lower_iff sc nt src).mpr ?_⟩
  subst s
  exact .var (i := 1) rfl (.var rfl)

end FrontierResearch.Lowering.SelectedBranch
