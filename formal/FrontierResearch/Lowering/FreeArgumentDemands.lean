import FrontierResearch.Lowering.SaturatedCalls

/-! Omit direct arguments to free-headed calls from the sharing obligations of
a head redex. The operand can be any open or closed raw term. -/
namespace FrontierResearch.Lowering.FreeArgumentDemands

open Problem5 Problem5.Omega Subject CriticalDemands

/-- Count occurrences of the parameter except direct arguments to free heads.
The index k is the number of local lambdas between this term and the parameter. -/
def count (k : Nat) : Term → Nat
  | .var i => if i = k then 1 else 0
  | .lam b => count (k + 1) b
  | .app f v => count k f +
      (if v = .var k ∧ FreeHeadLowering.freeHead (k + 1) f = true then 0 else count k v)

private theorem leaf (r : BodyReads n u d pre (.var i) t xs) (first : F1.FirstContext d) :
    ∃ ys : List Ty, ys.Sublist xs ∧ ys.length = count pre.length (.var i) ∧
      ∀ {p}, F1.HasKind [] p .star → (∀ a ∈ ys, Serves p a) →
        F1.HasType d (pre ++ p :: context n) (.var i) t := by
  obtain ⟨len, _, replay⟩ := r.result first
  exact ⟨xs, .refl _, by simpa [count, FixedOperator.occurrences, eq_comm] using len, replay⟩

private theorem body (r : BodyReads n u d pre b t xs) (first : F1.FirstContext d) :
    ∃ ys : List Ty, ys.Sublist xs ∧ ys.length = count pre.length b ∧
      ∀ {p}, F1.HasKind [] p .star → (∀ a ∈ ys, Serves p a) →
        F1.HasType d (pre ++ p :: context n) b t := by
  induction r with
  | copy arg => exact leaf (.copy arg) first
  | other ne h => exact leaf (u := u) (.other ne h) first
  | lam ka _ ih =>
    obtain ⟨ys, sub, len, replay⟩ := ih first
    exact ⟨ys, sub, len, fun kp use => .lam ka (replay kp use)⟩
  | @app d pre f a t xs v zs left right ihf ihv =>
    obtain ⟨fs, sf, lf, useF⟩ := ihf first
    by_cases passed : v = .var pre.length ∧ FreeHeadLowering.freeHead (pre.length + 1) f = true
    · obtain ⟨rfl, free⟩ := passed
      refine ⟨fs, sf.trans (List.sublist_append_left xs zs), by simp [count, free, lf], ?_⟩
      intro p kp uses
      have k := Shared.closed_kind (d := d) kp
      have before := useF kp uses
      have kt : F1.HasKind d t .star := by
        cases F1.Boundary.typing_is_proper before with | arr _ kt => exact kt
      have fn := SaturatedCalls.Mixed.retype_free_head free before (.arr k kt)
      exact .app fn (.var (by simp) k)
    · obtain ⟨as, sa, la, useA⟩ := ihv first
      refine ⟨fs ++ as, sf.append sa, by simp [count, passed, lf, la], ?_⟩
      intro p kp uses
      exact .app (useF kp (fun a ha => uses _ (List.mem_append_left _ ha)))
        (useA kp (fun a ha => uses _ (List.mem_append_right _ ha)))
  | gen _ ih =>
    obtain ⟨ys, sub, len, replay⟩ := ih ⟨inferInstance, first⟩
    refine ⟨ys, sub, by simpa using len, ?_⟩
    intro p kp uses
    have stable : p.rename Nat.succ = p := by
      rw [← ConversionNormal.substVarRename, Shared.closed_sub kp]
    apply F1.HasType.gen
    simpa [context, FreeHeadLowering.bottom, stable] using replay kp uses
  | inst _ hk ih =>
    obtain ⟨ys, sub, len, replay⟩ := ih first
    exact ⟨ys, sub, len, fun kp uses => .inst (replay kp uses) hk⟩
  | conv _ cv hk ih =>
    obtain ⟨ys, sub, len, replay⟩ := ih first
    exact ⟨ys, sub, len, fun kp uses => .conv (replay kp uses) cv hk⟩

/-- The retained requests occur, in order, in the original marked derivation.
A single declaration serving these requests restores the complete typing. -/
theorem requests (r : Reads n b u d vs t xs) (first : F1.FirstContext d) :
    ∃ ys : List Ty, ys.Sublist xs ∧ ys.length = count 0 b ∧
      ∀ {p}, F1.HasType [] (context n) u p → (∀ a ∈ ys, Serves p a) →
        F1.HasType d (context n) (Splice.apps (.app (.lam b) u) vs) t := by
  induction r with
  | @root d t xs r =>
    obtain ⟨ys, sub, len, replay⟩ := body r first
    refine ⟨ys, sub, len, ?_⟩
    intro p hu uses
    have hd := CriticalHead.empty_to_kinds (d := d) hu
    have inside := replay (F1.Boundary.typing_is_proper hu) uses
    exact .app (.lam (F1.Boundary.typing_is_proper hd) inside) hd
  | app _ hv ih =>
    obtain ⟨ys, sub, len, replay⟩ := ih first
    exact ⟨ys, sub, len, fun hu uses => by
      simpa [Splice.apps, List.foldl_append] using F1.HasType.app (replay hu uses) hv⟩
  | gen _ ih =>
    obtain ⟨ys, sub, len, replay⟩ := ih ⟨inferInstance, first⟩
    refine ⟨ys, sub, len, fun hu uses => ?_⟩
    apply F1.HasType.gen
    simpa [context, FreeHeadLowering.bottom] using replay hu uses
  | inst _ hk ih =>
    obtain ⟨ys, sub, len, replay⟩ := ih first
    exact ⟨ys, sub, len, fun hu uses => .inst (replay hu uses) hk⟩
  | conv _ cv hk ih =>
    obtain ⟨ys, sub, len, replay⟩ := ih first
    exact ⟨ys, sub, len, fun hu uses => .conv (replay hu uses) cv hk⟩

/-- One remaining use can choose the operand's own request. If all uses
are omitted, the independent operand typing also covers erasure. -/
theorem restore (first : F1.FirstContext d) (bound : count 0 b ≤ 1)
    (seed : F1.HasType [] (context n) u a)
    (typed : F1.HasType d (context n) (Splice.apps (inst b u) vs) t) :
    F1.HasType d (context n) (Splice.apps (.app (.lam b) u) vs) t := by
  obtain ⟨xs, r⟩ := requests_of_reduct typed
  obtain ⟨ys, sub, len, replay⟩ := requests r first
  have small := len ▸ bound
  cases ys with
  | nil => exact replay seed (by simp)
  | cons a rest =>
    cases rest with
    | nil =>
      have hu := (r.result first).2.1 a (List.Sublist.mem (by simp) sub)
      have self : Serves a a := .var rfl (F1.Boundary.typing_is_proper hu)
      exact replay hu (by simpa using self)
    | cons => simp at small

/-- If even one occurrence is present, its marked typing supplies the
independent operand type. This includes the case when every use is passed. -/
theorem restore_used (first : F1.FirstContext d) (bound : count 0 b ≤ 1)
    (used : 0 < FixedOperator.occurrences 0 b)
    (typed : F1.HasType d (context n) (Splice.apps (inst b u) vs) t) :
    F1.HasType d (context n) (Splice.apps (.app (.lam b) u) vs) t := by
  obtain ⟨xs, r⟩ := requests_of_reduct typed
  obtain ⟨len, each, _⟩ := r.result first
  cases xs with
  | nil => simp at len; omega
  | cons a rest => exact restore first bound (each a (by simp)) typed

/-- Characterize typability on this syntactic class. The reduct and operand
may have different original contexts and independent higher-level histories. -/
theorem typable_iff (bound : count 0 b ≤ 1) :
    F1.Typable (Splice.apps (.app (.lam b) u) vs) ↔
      F1.Typable (Splice.apps (inst b u) vs) ∧ F1.Typable u := by
  constructor
  · intro typed
    have arg := CriticalHead.operand_typable typed
    obtain ⟨d, g, t, first, wf, h⟩ := typed
    exact ⟨⟨d, g, t, first, wf, SubjectPreservation.typing_step h wf
      (CriticalHead.beta_spine (.beta _ _) vs)⟩, arg⟩
  · rintro ⟨red, arg⟩
    let n := max (SingleRedex.freeWidth (Splice.apps (inst b u) vs)) (SingleRedex.freeWidth u)
    obtain ⟨p, hp⟩ := CriticalHead.common_context (n := n) arg (Nat.le_max_right ..)
    obtain ⟨t, ht⟩ := CriticalHead.common_context (n := n) red (Nat.le_max_left ..)
    have wf : SubjectPreservation.WellFormed [] (context n) := by
      intro z hz
      exact (List.mem_replicate.mp hz).2 ▸ F1.HasKind.all (F1.HasKind.var rfl)
    exact ⟨[], _, t, trivial, wf, restore trivial bound hp ht⟩

/-- This restriction concerns every critical head, including open operands. -/
theorem critical_two (c : CriticalHead.Critical (Splice.apps (.app (.lam b) u) vs)) : 2 ≤ count 0 b := by
  apply Classical.byContradiction
  intro low
  have red := c.smaller _ (.step (CriticalHead.beta_spine (.beta b u) vs))
  exact c.fails ((typable_iff (by omega)).mpr ⟨red, c.operand⟩)

/-- Any counterexample to full collapse has a critical head of this shape. -/
theorem counterexample_iff :
    (∃ m, Omega.Typable m ∧ ¬ F1.Typable m) ↔
      ∃ b u vs, 2 ≤ count 0 b ∧ CriticalHead.Critical (Splice.apps (.app (.lam b) u) vs) := by
  constructor
  · intro bad
    obtain ⟨b, u, vs, _, c⟩ := CriticalHead.exists_critical_head bad
    exact ⟨b, u, vs, critical_two c, c⟩
  · rintro ⟨b, u, vs, _, c⟩
    exact ⟨_, c.source, c.fails⟩

end FrontierResearch.Lowering.FreeArgumentDemands
