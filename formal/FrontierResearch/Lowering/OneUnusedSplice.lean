import FrontierResearch.Lowering.SpliceFirst
import FrontierResearch.Lowering.SpliceOmega
import FrontierResearch.Lowering.AtomicNormal

/-! A single occurrence of the outer projection and one unused binder. -/
namespace FrontierResearch.Lowering.OneUnusedSplice

open Problem5 Problem5.Omega Splice ObserverVariable SingleRedex FixedOperator
open NonErasingControl (uses nonErasing)
open ProjectionGuard (unusedBinders)
open FixedResultReduction (argument_typable)

/-- In the context y:B, x:A, this is (λz.x) u. -/
def payload (u : Term) : Term := .app (.lam (.var 2)) u

/-- The inner projection can guard all redexes and all unused binders of u. -/
def selected (u : Term) : Term := ProjectionGuard.operator (payload u)

/-- λr x y. r (selected u) y K, where K = λa b.a. -/
def test (u : Term) : Term := Splice.operator (selected u) (.var 0) [K]

private theorem append_source (h : HasType d g m a) (extra : List Ty) :
    HasType d (g ++ extra) m a := by
  induction h generalizing extra with
  | var look hk =>
    obtain ⟨bound,_⟩ := List.getElem?_eq_some_iff.mp look
    exact .var (by simpa [List.getElem?_append, bound] using look) hk
  | lam hk _ ih => exact .lam hk (ih extra)
  | app _ _ f u => exact .app (f extra) (u extra)
  | gen _ ih => apply HasType.gen; rw [List.map_append]; exact ih _
  | inst _ hk ih => exact .inst (ih extra) hk
  | conv _ c hk ih => exact .conv (ih extra) c hk

private theorem source_payload (h : HasType [] [] u a) : HasType D G (payload u) X := by
  have under := PointwiseSource.substitute_types (e := D) (s := Ty.var) h
    (fun {_ _} look => by simp at look)
  have typed : HasType D G u a := by
    simpa [ConversionCore.tyIdentity] using append_source under G
  exact .app (.lam (LocalKinding.proper typed) (.var (i := 2) rfl (.var rfl))) typed

private theorem first_payload (h : F1.HasType [] [] u a) : F1.HasType D G (payload u) X := by
  have under := F1Abstraction.type_subst (e := D) (s := Ty.var) h
    (fun {_ _} look _ => by simp at look)
  have empty : F1.HasType D [] u a := by simpa [ConversionCore.tyIdentity] using under
  have typed : F1.HasType D G u a := by
    simpa [Subject.rename_id] using
      SubjectPreservation.typing_rename empty id (g' := G) (fun {_ _} look => by simp at look)
  exact .app (.lam (F1.Boundary.typing_is_proper typed) (.var (i := 2) rfl (.var rfl))) typed

/-- An index outside the free-variable width has no occurrences. -/
theorem no_far_use (m : Term) (i : Nat) (bound : freeWidth m ≤ i) :
    occurrences i m = 0 := by
  induction m generalizing i with
  | var j =>
    change j + 1 ≤ i at bound
    simp [occurrences, show i ≠ j by omega]
  | lam b ih =>
    exact ih (i+1) (by simp only [freeWidth] at bound; omega)
  | app f v ihf ihv =>
    simp [occurrences, ihf i (Nat.max_le.mp bound).1, ihv i (Nat.max_le.mp bound).2]

private theorem no_unused (h : nonErasing m = true) : unusedBinders m = 0 := by
  induction m with
  | var => rfl
  | lam b ih =>
    simp only [nonErasing, Bool.and_eq_true] at h
    simp [unusedBinders, h.1, ih h.2]
  | app f v ihf ihv =>
    simp only [nonErasing, Bool.and_eq_true] at h
    simp [unusedBinders, ihf h.1, ihv h.2]

private theorem yx_first (t : Ty) (mem : t ∈ G) : F1.HasKind D t .star := by
  simp only [G, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl <;> exact .var rfl

/-- The projection guard is well scoped when its index and all renamed variables are. -/
theorem guard_scope (m : Term) (r : Nat) (ren : Nat → Nat) (bound : r < n)
    (good : ∀ i, i < freeWidth m → ren i < n) : freeWidth (ProjectionGuard.guard r ren m) ≤ n := by
  induction m generalizing n r ren with
  | var i =>
    have hi := good i (Nat.lt_succ_self i)
    exact hi
  | lam b ih =>
    have under : freeWidth (ProjectionGuard.guard (r+1) (upRen ren) b) ≤ n+1 := by
      apply ih _ _ (by omega)
      intro i hi
      cases i with
      | zero => simp [upRen]
      | succ i =>
        have small : i < freeWidth (.lam b) := by simp only [freeWidth]; omega
        have smaller := good i small
        simpa [upRen] using smaller
    simp only [ProjectionGuard.guard, freeWidth]
    omega
  | app f t hf ht =>
    have left := hf r ren bound (fun i hi => good i (Nat.lt_of_lt_of_le hi (Nat.le_max_left _ _)))
    have right := ht r ren bound (fun i hi => good i (Nat.lt_of_lt_of_le hi (Nat.le_max_right _ _)))
    simp only [ProjectionGuard.guard, freeWidth, Term.identity]
    omega

private theorem selected_scope (scope : freeWidth u = 0) : freeWidth (selected u) ≤ 2 := by
  have guard := guard_scope (payload u) 0 Nat.succ (n := 3) (by decide) (by
    intro i hi
    simp [payload, freeWidth, scope] at hi
    omega)
  change freeWidth (ProjectionGuard.guard 0 Nat.succ (payload u)) - 1 ≤ 2
  omega

/-- Exactly three term arguments follow r. The closed normal subject contains
one use of r and one unused binder, the second lambda inside K. -/
theorem shape (scope : freeWidth u = 0) :
    freeWidth (test u) = 0 ∧ redexes (test u) = 0 ∧ unusedBinders (test u) = 1 ∧
    occurrences 0 (.lam (.lam (apps (.app (.app (.var 2) (selected u)) (.var 0)) [K]))) = 1 ∧
    OneUseSpine.headArity (apps (.app (.app (.var 2) (selected u)) (.var 0)) [K]) = 3 := by
  have hs := selected_scope scope
  have unused : unusedBinders (selected u) = 0 := no_unused (ProjectionGuard.operator_nonErasing _ _)
  have ux : uses 1 (selected u) = true := by
    simp [selected, payload, ProjectionGuard.operator, ProjectionGuard.guard, uses, upRen]
  have normal : redexes (selected u) = 0 := ProjectionGuard.guard_normal _ _ _
  refine ⟨?_, ?_, ?_, ?_, rfl⟩
  · simp [test, Splice.operator, apps, freeWidth, Term.kestrel]
    omega
  · change 0 + (0 + (0 + 0 + redexes (selected u)) + 0) + 0 = 0
    omega
  · simp [test, Splice.operator, apps, unusedBinders, Term.kestrel, uses, ux, unused]
  · simp [apps, occurrences, Term.kestrel, no_far_use _ _ hs]

private theorem scoped_test (scope : freeWidth u = 0) : Scoped (selected u) (.var 0) [K] := by
  refine ⟨selected_scope scope, by decide, ?_⟩
  intro v mem
  rcases List.mem_singleton.mp mem with rfl
  decide

/-- The selected computation recovers u before the wrapper discards it. -/
theorem selected_first_iff (scope : freeWidth u = 0) :
    F1.HasType D G (apps (selected u) [K]) X ↔ F1.Typable u := by
  constructor
  · intro h
    have wrapped : F1.Typable (ProjectionGuard.closedTest (payload u)) :=
      ⟨D,G,X,⟨inferInstance, inferInstance, trivial⟩,yx_first,h⟩
    exact argument_typable (ProjectionGuard.closedTest_first_reflect wrapped)
  · intro h
    obtain ⟨a,typed⟩ := closed_first h scope
    exact ProjectionGuard.closedTest_first (first_payload typed)

/-- The same fixed judgment exists on the source side for every closed
Fω program, independently of what result type that program has. -/
theorem selected_source (h : HasType [] [] u a) :
    HasType D G (apps (selected u) [K]) X :=
  ProjectionGuard.closedTest_source (source_payload h)

/-- The open, atomic-result computation alone already tests full collapse.
Its only operand is K, whose second binder goes unused. -/
theorem collapse_iff_selected : (∀ m, Omega.Typable m → F1.Typable m) ↔
    ∀ {u a}, HasType [] [] u a → F1.HasType D G (apps (selected u) [K]) X := by
  constructor
  · intro all u a h
    exact (selected_first_iff (Nat.eq_zero_of_le_zero (source_scope h))).mpr
      (all u ⟨[],[],a,by simp,h⟩)
  · intro each
    apply collapse_iff_canonical.mpr
    intro u a h
    have sc := Nat.eq_zero_of_le_zero (source_scope h)
    exact (canonical_first_iff sc).mpr ((selected_first_iff sc).mp (each h))

/-- The pointwise equivalence includes closed payloads without a source typing. -/
theorem first_iff (sc : freeWidth u = 0) :
    F1.HasType [] [] (test u) (.arr W W) ↔ F1.Typable u := by
  have part := SpliceFirst.first_iff (scoped_test sc)
  exact ⟨fun h => (selected_first_iff sc).mp (part.mp h).1, fun h =>
    part.mpr ⟨(selected_first_iff sc).mpr h, ⟨Y,.var rfl (.var rfl)⟩⟩⟩

/-- Testing this family with one projection use, three head arguments and
one unused binder suffices for the full open-term question in the formal calculus. -/
theorem collapse_iff_test : (∀ m, Omega.Typable m → F1.Typable m) ↔
    ∀ {u a}, HasType [] [] u a → F1.HasType [] [] (test u) (.arr W W) := by
  constructor
  · intro all u a h
    exact (first_iff (Nat.eq_zero_of_le_zero (source_scope h))).mpr (all u ⟨[],[],a,by simp,h⟩)
  · intro each
    apply collapse_iff_selected.mpr
    intro u a h
    have sc := Nat.eq_zero_of_le_zero (source_scope h)
    exact (selected_first_iff sc).mpr ((first_iff sc).mp (each h))

/-- A normal unconditionally first-order-typable raw operator can still fail
at the proposed exact type: take the untypable self-application loop as payload. -/
theorem loop_control : F1.Typable (test (.app Term.selfApp Term.selfApp)) ∧
    ¬ F1.HasType [] [] (test (.app Term.selfApp Term.selfApp)) (.arr W W) :=
  ⟨normal_typable (shape (u := .app Term.selfApp Term.selfApp) (by decide)).2.1,
   fun h => HeadNormalization.loop_not_typable ((first_iff (by decide)).mp h)⟩

/-- Every closed Fω payload generates a normal test at exactly W→W. -/
theorem source (h : HasType [] [] u a) : HasType [] [] (test u) (.arr W W) :=
  (SpliceOmega.omega_iff (scoped_test (Nat.eq_zero_of_le_zero (source_scope h)))).mpr
    ⟨selected_source h, ⟨Y,.var rfl (.var rfl)⟩⟩

end FrontierResearch.Lowering.OneUnusedSplice
