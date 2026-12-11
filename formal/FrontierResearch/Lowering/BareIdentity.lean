import FrontierResearch.Lowering.CallCompatibleIdentity
import FrontierResearch.Lowering.CriticalAlignment
import FrontierResearch.Lowering.SaturatedCalls

/-! Filter the marked requests needed to restore identity heads, with or
without retyping direct arguments to free-headed calls. -/
namespace FrontierResearch.Lowering.BareIdentity

open Problem5 Problem5.Omega Subject SubjectPreservation CriticalDemands
open CallCompatibleIdentity

/-- A marked variable counts once unless it is immediately given an
argument. That argument is still visited; additional arguments are too. -/
def count (k : Nat) : Term → Nat
  | .var i => if i = k then 1 else 0
  | .lam b => count (k+1) b
  | .app f v => (if f = .var k then 0 else count k f) + count k v

/-- A false entry still consumes one location in the marked derivation. -/
private def mask (dropFree : Bool) (k : Nat) : Term → List Bool
  | .var i => if i = k then [true] else []
  | .lam b => mask dropFree (k + 1) b
  | .app f v =>
      (if f = .var k then [false] else mask dropFree k f) ++
      (if dropFree = true ∧ FreeHeadLowering.freeHead (k + 1) f = true ∧ v = .var k
       then [false] else mask dropFree k v)

private def keep : List Bool → List Ty → List Ty
  | true :: bs, t :: ts => t :: keep bs ts
  | false :: bs, _ :: ts => keep bs ts
  | _, _ => []

private def selected (dropFree : Bool) (k : Nat) (b : Term) (xs : List Ty) : List Ty :=
  keep (mask dropFree k b) xs

/-- Keep the bare requests of an actual marked typing, in their original order. -/
def bareRequests (k : Nat) (b : Term) (xs : List Ty) : List Ty := selected false k b xs

/-- Count bare occurrences outside direct arguments to free-headed calls. -/
def requiredCount (k : Nat) (b : Term) : Nat := (mask true k b).count true

/-- For the same body, keep just those requests in the actual occurrence list. -/
def requiredRequests (k : Nat) (b : Term) (xs : List Ty) : List Ty := selected true k b xs

private theorem mask_length (dropFree : Bool) (b : Term) (k : Nat) :
    (mask dropFree k b).length = FixedOperator.occurrences k b := by
  induction b generalizing k with
  | var i => by_cases eq : i = k <;> simp [mask, FixedOperator.occurrences, eq, Ne.symm]
  | lam b ih => exact ih (k + 1)
  | app f v ihf ihv =>
    by_cases fn : f = .var k
    · subst f
      have free : FreeHeadLowering.freeHead (k + 1) (.var k) = false := decide_eq_false (Nat.not_succ_le_self k)
      simp [mask, free, FixedOperator.occurrences, ihv, Nat.add_comm]
    · by_cases pass : dropFree = true ∧ FreeHeadLowering.freeHead (k + 1) f = true ∧ v = .var k
      · obtain ⟨rfl, free, rfl⟩ := pass
        simp [mask, fn, free, FixedOperator.occurrences, ihf]
      · simp [mask, fn, pass, FixedOperator.occurrences, ihf, ihv]

private theorem bare_count (k : Nat) (b : Term) : (mask false k b).count true = count k b := by
  induction b generalizing k with
  | var i => by_cases eq : i = k <;> simp [mask, count, eq]
  | lam b ih => exact ih (k + 1)
  | app f v ihf ihv =>
    by_cases fn : f = .var k <;> simp [mask, count, fn, List.count_append, ihf, ihv]

private theorem keep_length (bs : List Bool) (xs : List Ty) (len : bs.length = xs.length) :
    (keep bs xs).length = bs.count true := by
  induction bs generalizing xs with
  | nil => cases xs <;> simp [keep]
  | cons b bs ih =>
    cases xs with
    | nil => simp at len
    | cons x xs => cases b <;> simp_all [keep]

private theorem keep_append (bs : List Bool) (xs : List Ty) (len : bs.length = xs.length)
    (cs : List Bool) (ys : List Ty) : keep (bs ++ cs) (xs ++ ys) = keep bs xs ++ keep cs ys := by
  induction bs generalizing xs with
  | nil => cases xs <;> simp_all [keep]
  | cons b bs ih =>
    cases xs with
    | nil => simp at len
    | cons x xs => cases b <;> simp_all [keep]

private theorem keep_subset (bs : List Bool) (xs : List Ty) : ∀ a ∈ keep bs xs, a ∈ xs := by
  induction bs generalizing xs with
  | nil => cases xs <;> simp [keep]
  | cons b bs ih =>
    cases xs with
    | nil => simp [keep]
    | cons x xs =>
      cases b with
      | false => exact fun _ h => List.mem_cons_of_mem _ (ih xs _ h)
      | true =>
        intro a ha
        rcases List.mem_cons.mp ha with rfl | h
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (ih xs _ h)

private theorem move_identity (h : F1.HasType d g Term.identity a) :
    F1.HasType d e Term.identity a := by
  have trimmed := FixedOperator.take_context h (n := 0) (by decide)
  have shut : F1.HasType d [] Term.identity a := by simpa using trimmed
  exact typing_rename shut id (by simp)

private theorem identity_at (h : F1.HasType [] [] Term.identity a) :
    F1.HasType d g Term.identity a := by
  have weak := F1Abstraction.type_subst (e := d) (s := Ty.var) h (by simp)
  exact move_identity (by simpa [ConversionCore.tyIdentity] using weak)

/-- A particular typing I : a → t coerces any occurrence of v : a to
v : t in the new environment. Prove the conversion first on one variable. -/
private theorem same_argument (old : F1.HasType d oldEnv Term.identity (.arr a t))
    (arg : F1.HasType d g v a) : F1.HasType d g v t := by
  have ka := F1.Boundary.typing_is_proper arg
  have wf : WellFormed d [a] := by simpa [WellFormed] using ka
  have one : F1.HasType d [a] (.var 0) t := typing_step
    (.app (move_identity old) (.var rfl ka)) wf (.beta (.var 0) (.var 0))
  apply typing_subst one wf (s := fun _ => v)
  intro i z look
  cases i with
  | zero => cases look; exact arg
  | succ i => simp at look

private theorem replay_body (dropFree : Bool) (r : BodyReads n Term.identity d pre b t xs)
    (first : F1.FirstContext d) (kp : F1.HasKind [] p .star) (calls : Calls p)
    (use : ∀ a ∈ selected dropFree pre.length b xs, Serves p a) :
    F1.HasType d (pre ++ p :: context n) b t := by
  induction r with
  | @copy d pre t arg =>
    apply ((BodyReads.copy arg).result first).2.2 kp
    simpa [selected, mask, keep] using use
  | other ne h => exact ((BodyReads.other (u := Term.identity) ne h).result first).2.2 kp (by simp)
  | lam ka _ ih => exact .lam ka (ih first use)
  | @app d pre f a t xs v zs rf rv ihf ihv =>
    by_cases fn : f = .var pre.length
    · subst f
      have size : xs.length = 1 := by simpa [FixedOperator.occurrences] using (rf.result first).1
      obtain ⟨_, rfl⟩ := List.length_eq_one_iff.mp size
      have free : FreeHeadLowering.freeHead (pre.length + 1) (.var pre.length) = false :=
        decide_eq_false (Nat.not_succ_le_self pre.length)
      have uses : ∀ a ∈ selected dropFree pre.length v zs, Serves p a := by
        simpa [selected, mask, free, keep] using use
      exact calls (.var (by simp) (Shared.closed_kind kp)) (same_argument rf.operand (ihv first uses))
    · have size := (mask_length dropFree f pre.length).trans (rf.result first).1.symm
      by_cases pass : dropFree = true ∧ FreeHeadLowering.freeHead (pre.length + 1) f = true ∧ v = .var pre.length
      · obtain ⟨rfl, free, rfl⟩ := pass
        have skip : keep [false] zs = [] := by cases zs <;> rfl
        have uses : ∀ a ∈ selected true pre.length f xs, Serves p a := by
          simpa [selected, mask, fn, free, keep_append _ _ size, skip] using use
        have before := ihf first uses
        have kt : F1.HasKind d t .star := by
          cases F1.Boundary.typing_is_proper before with | arr _ kt => exact kt
        have k := Shared.closed_kind (d := d) kp
        exact .app (SaturatedCalls.Mixed.retype_free_head free before (.arr k kt)) (.var (by simp) k)
      · have uses : ∀ a ∈ selected dropFree pre.length f xs ++ selected dropFree pre.length v zs,
              Serves p a := by
          simpa only [selected, mask, if_neg fn, if_neg pass, keep_append _ _ size] using use
        exact .app (ihf first (fun a ha => uses _ (List.mem_append_left _ ha)))
          (ihv first (fun a ha => uses _ (List.mem_append_right _ ha)))
  | gen _ ih =>
    have stable : p.rename Nat.succ = p := by
      rw [← ConversionNormal.substVarRename, Shared.closed_sub kp]
    apply F1.HasType.gen
    simpa [context, FreeHeadLowering.bottom, stable] using ih ⟨inferInstance, first⟩ (by simpa using use)
  | inst _ hk ih => exact .inst (ih first use) hk
  | conv _ cv hk ih => exact .conv (ih first use) cv hk

private theorem replay (dropFree : Bool) (r : Reads n b Term.identity d vs t xs)
    (first : F1.FirstContext d) (prod : F1.HasType [] [] Term.identity p) (calls : Calls p)
    (use : ∀ a ∈ selected dropFree 0 b xs, Serves p a) :
    F1.HasType d (context n) (Splice.apps (.app (.lam b) Term.identity) vs) t := by
  induction r with
  | root br =>
    have kp := F1.Boundary.typing_is_proper prod
    exact .app (.lam (Shared.closed_kind kp) (replay_body dropFree br first kp calls use)) (identity_at prod)
  | app _ hv ih =>
    simpa [Splice.apps, List.foldl_append] using F1.HasType.app (ih first use) hv
  | gen _ ih =>
    apply F1.HasType.gen
    simpa [context, FreeHeadLowering.bottom] using ih ⟨inferInstance, first⟩ use
  | inst _ hk ih => exact .inst (ih first use) hk
  | conv _ cv hk ih => exact .conv (ih first use) cv hk

private theorem read_selected (dropFree : Bool) (r : Reads n b Term.identity d vs t xs)
    (first : F1.FirstContext d) :
    let ys := selected dropFree 0 b xs
    ys.length = (mask dropFree 0 b).count true ∧ (∀ a ∈ ys, F1.HasType [] [] Term.identity a) ∧
      ∀ {p}, F1.HasType [] [] Term.identity p → Calls p → (∀ a ∈ ys, Serves p a) →
        F1.HasType d (context n) (Splice.apps (.app (.lam b) Term.identity) vs) t := by
  obtain ⟨len, each, _⟩ := r.result first
  exact ⟨keep_length _ xs ((mask_length dropFree b 0).trans len.symm),
    fun a ha => move_identity (each a (keep_subset _ xs a ha)), fun prod calls use =>
      replay dropFree r first prod calls use⟩

private theorem selected_iff (dropFree : Bool) (first : F1.FirstContext d) :
    F1.HasType d (context n) (Splice.apps (.app (.lam b) Term.identity) vs) t ↔
      ∃ xs, Reads n b Term.identity d vs t xs ∧
        CriticalAlignment.ClosedCommon Term.identity (selected dropFree 0 b xs) := by
  constructor
  · intro h
    obtain ⟨xs, read, p, prod, uses⟩ := (CriticalDemands.original_iff first).mp h
    exact ⟨xs, read, p, F1.Embedding.hasType_embed (move_identity prod),
      fun a ha => F1.Embedding.hasType_embed (uses a (keep_subset _ xs a ha))⟩
  · rintro ⟨xs, read, q, source, bare⟩
    obtain ⟨_, each, rebuild⟩ := read_selected dropFree read first
    let ys := selected dropFree 0 b xs
    obtain ⟨p, prod, uses, calls⟩ := finite_bare source ys.get
      (fun i => F1.Boundary.typing_is_proper (each _ (List.get_mem ys i)))
      (fun i => bare _ (List.get_mem ys i))
    apply rebuild prod calls
    intro a ha
    obtain ⟨i, rfl⟩ := List.get_of_mem (l := ys) ha
    exact uses i

private theorem restore_selected (dropFree : Bool) (first : F1.FirstContext d)
    (bound : (mask dropFree 0 b).count true ≤ 1)
    (typed : F1.HasType d (context n) (Splice.apps (Subject.inst b Term.identity) vs) t) :
    F1.HasType d (context n) (Splice.apps (.app (.lam b) Term.identity) vs) t := by
  obtain ⟨xs, r⟩ := requests_of_reduct typed
  obtain ⟨len, each, rebuild⟩ := read_selected dropFree r first
  have small := len ▸ bound
  cases eq : selected dropFree 0 b xs with
  | nil =>
    obtain ⟨p, prod, _, calls⟩ := one_bare F1.polymorphicIdentity
    exact rebuild prod calls (by simp [eq])
  | cons a rest =>
    cases rest with
    | nil =>
      obtain ⟨p, prod, serves, calls⟩ := one_bare (each a (by simp [eq]))
      exact rebuild prod calls (by simpa [eq] using serves)
    | cons => simp [eq] at small

private theorem critical_count (dropFree : Bool)
    (c : CriticalHead.Critical (Splice.apps (.app (.lam b) Term.identity) vs)) :
    2 ≤ (mask dropFree 0 b).count true := by
  apply Classical.byContradiction
  intro small
  have step := CriticalHead.beta_spine (Step.beta b Term.identity) vs
  obtain ⟨t, typed⟩ := CriticalHead.common_context (c.smaller _ (.step step)) (Nat.le_refl _)
  have wf : WellFormed [] (context (SingleRedex.freeWidth (Splice.apps (inst b Term.identity) vs))) := by
    intro z hz
    exact (List.mem_replicate.mp hz).2 ▸ F1.HasKind.all (F1.HasKind.var rfl)
  exact c.fails ⟨[], _, t, trivial, wf, restore_selected dropFree trivial (by omega) typed⟩

/-- Reading the left-to-right list of a marked derivation gives one actual,
closed identity type per bare occurrence. Serving those entries suffices
when the declaration also acts as identity at each applied occurrence. -/
theorem requests (r : Reads n b Term.identity d vs t xs) (first : F1.FirstContext d) :
    let ys := bareRequests 0 b xs
    ys.length = count 0 b ∧ (∀ a ∈ ys, F1.HasType [] [] Term.identity a) ∧
      ∀ {p}, F1.HasType [] [] Term.identity p → Calls p → (∀ a ∈ ys, Serves p a) →
        F1.HasType d (context n) (Splice.apps (.app (.lam b) Term.identity) vs) t := by
  simpa only [bareRequests, bare_count] using read_selected false r first

/-- Read the bare requests outside direct arguments to free heads and replay the original typing. -/
theorem required_requests (r : Reads n b Term.identity d vs t xs) (first : F1.FirstContext d) :
    let ys := requiredRequests 0 b xs
    ys.length = requiredCount 0 b ∧ (∀ a ∈ ys, F1.HasType [] [] Term.identity a) ∧
      ∀ {p}, F1.HasType [] [] Term.identity p → Calls p → (∀ a ∈ ys, Serves p a) →
        F1.HasType d (context n) (Splice.apps (.app (.lam b) Term.identity) vs) t := read_selected true r first

/-- Exact reconstruction requires a common Fω declaration only for the
bare requests of some actual reduct typing. Applied occurrences impose no
further compatibility test, even if their original requested types conflict. -/
theorem exact_iff (first : F1.FirstContext d) :
    F1.HasType d (context n) (Splice.apps (.app (.lam b) Term.identity) vs) t ↔
      ∃ xs, Reads n b Term.identity d vs t xs ∧
        CriticalAlignment.ClosedCommon Term.identity (bareRequests 0 b xs) := selected_iff false first

/-- Only the remaining bare requests of some reduct typing must share a closed Fω source. -/
theorem required_exact_iff (first : F1.FirstContext d) :
    F1.HasType d (context n) (Splice.apps (.app (.lam b) Term.identity) vs) t ↔
      ∃ xs, Reads n b Term.identity d vs t xs ∧
        CriticalAlignment.ClosedCommon Term.identity (requiredRequests 0 b xs) := selected_iff true first

/-- At most one bare occurrence suffices for the exact result to survive
head expansion in the uniform outer context. All other occurrences may call x. -/
theorem restore (first : F1.FirstContext d) (bound : count 0 b ≤ 1)
    (typed : F1.HasType d (context n) (Splice.apps (Subject.inst b Term.identity) vs) t) :
    F1.HasType d (context n) (Splice.apps (.app (.lam b) Term.identity) vs) t := restore_selected false first (by simpa only [bare_count] using bound) typed

/-- With at most one remaining bare use, restore the original exact result. -/
theorem restore_required (first : F1.FirstContext d) (bound : requiredCount 0 b ≤ 1)
    (typed : F1.HasType d (context n) (Splice.apps (Subject.inst b Term.identity) vs) t) :
    F1.HasType d (context n) (Splice.apps (.app (.lam b) Term.identity) vs) t := restore_selected true first bound typed

/-- A critical head supplied by I therefore has at least two bare uses,
however many other occurrences call the variable. -/
theorem critical_two_bare (c : CriticalHead.Critical (Splice.apps (.app (.lam b) Term.identity) vs)) :
    2 ≤ count 0 b := by
  simpa only [bare_count] using critical_count false c

/-- In a critical identity head, at least two bare uses lie outside direct arguments to free heads. -/
theorem critical_two_required (c : CriticalHead.Critical (Splice.apps (.app (.lam b) Term.identity) vs)) :
    2 ≤ requiredCount 0 b := critical_count true c

end FrontierResearch.Lowering.BareIdentity
