import FrontierResearch.Lowering.CallCompatibleIdentity
import FrontierResearch.Lowering.CriticalAlignment

/-! Count only unapplied occurrences of the head binder. Each actual
identity call can be replayed independently of its original arrow type. -/
namespace FrontierResearch.Lowering.BareIdentity

open Problem5 Problem5.Omega Subject SubjectPreservation CriticalDemands
open CallCompatibleIdentity

/-- A marked variable counts once unless it is immediately given an
argument. That argument is still visited; additional arguments are too. -/
def count (k : Nat) : Term → Nat
  | .var i => if i = k then 1 else 0
  | .lam b => count (k+1) b
  | .app f v => (if f = .var k then 0 else count k f) + count k v

private def mask (k : Nat) : Term → List Bool
  | .var i => if i = k then [true] else []
  | .lam b => mask (k+1) b
  | .app f v => (if f = .var k then [false] else mask k f) ++ mask k v

private def keep : List Bool → List Ty → List Ty
  | true :: bs, t :: ts => t :: keep bs ts
  | false :: bs, _ :: ts => keep bs ts
  | _, _ => []

/-- In an existing marked typing, keep the requests at precisely the bare
uses. The full list is in left-to-right occurrence order. -/
def bareRequests (k : Nat) (b : Term) (xs : List Ty) : List Ty := keep (mask k b) xs

private theorem mask_length (b : Term) (k : Nat) : (mask k b).length = FixedOperator.occurrences k b := by
  induction b generalizing k with
  | var i => by_cases h : i = k <;> simp [mask, FixedOperator.occurrences, h, Ne.symm]
  | lam b ih => exact ih (k+1)
  | app f v ihf ihv =>
    by_cases h : f = .var k
    · subst f; simp [mask, FixedOperator.occurrences, ihv, Nat.add_comm]
    · simp [mask, h, FixedOperator.occurrences, ihf, ihv]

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

private theorem leaf (r : BodyReads n Term.identity d pre (.var i) t xs)
    (first : F1.FirstContext d) :
    ∃ ys : List Ty, ys = bareRequests pre.length (.var i) xs ∧ ys.length = count pre.length (.var i) ∧
      (∀ a ∈ ys, F1.HasType [] [] Term.identity a) ∧
      ∀ {p}, F1.HasKind [] p .star → Calls p → (∀ a ∈ ys, Serves p a) →
        F1.HasType d (pre ++ p :: context n) (.var i) t := by
  obtain ⟨len, each, replay⟩ := r.result first
  refine ⟨xs, ?_, ?_, fun a ha => move_identity (each a ha), fun kp _ look => replay kp look⟩
  · by_cases h : i = pre.length
    · have size : xs.length = 1 := by simpa [FixedOperator.occurrences,h] using len
      rcases List.length_eq_one_iff.mp size with ⟨a,rfl⟩
      simp [bareRequests,mask,keep,h]
    · have size : xs.length = 0 := by simpa [FixedOperator.occurrences,h,Ne.symm h] using len
      obtain rfl := List.length_eq_zero_iff.mp size
      simp [bareRequests,mask,keep,h]
  · simpa [count, FixedOperator.occurrences, eq_comm] using len

private theorem filtered_body (r : BodyReads n Term.identity d pre b t xs)
    (first : F1.FirstContext d) :
    ∃ ys : List Ty, ys = bareRequests pre.length b xs ∧ ys.length = count pre.length b ∧
      (∀ a ∈ ys, F1.HasType [] [] Term.identity a) ∧
      ∀ {p}, F1.HasKind [] p .star → Calls p → (∀ a ∈ ys, Serves p a) →
        F1.HasType d (pre ++ p :: context n) b t := by
  induction r with
  | copy arg => exact leaf (.copy arg) first
  | other ne h => exact leaf (.other ne h) first
  | lam ka _ ih =>
    obtain ⟨ys, pos, len, each, replay⟩ := ih first
    exact ⟨ys, pos, len, each, fun kp calls use => .lam ka (replay kp calls use)⟩
  | @app d pre f a t xs v zs rf rv ihf ihv =>
    obtain ⟨right, pr, nr, eachR, useR⟩ := ihv first
    by_cases marked : f = .var pre.length
    · subst f
      have size : xs.length = 1 := by simpa [FixedOperator.occurrences] using (rf.result first).1
      have skip : keep [false] xs = [] := by cases xs <;> simp [keep]
      refine ⟨right, ?_, by simpa [count] using nr, eachR, ?_⟩
      · change right = keep ((if Term.var pre.length = .var pre.length then [false] else _) ++ mask pre.length v) (xs ++ zs)
        rw [if_pos rfl, keep_append _ _ (by simpa using size.symm), skip, List.nil_append]
        exact pr
      intro p kp calls look
      have arg := same_argument rf.operand (useR kp calls look)
      exact calls (.var (by simp) (Shared.closed_kind kp)) arg
    · obtain ⟨left, pl, nl, eachL, useL⟩ := ihf first
      have sameLen := (mask_length f pre.length).trans (rf.result first).1.symm
      refine ⟨left ++ right, ?_, by simp [count, marked, nl, nr], ?_, ?_⟩
      · simp only [pl, pr, bareRequests, mask, if_neg marked, keep_append _ _ sameLen]
      · intro z hz
        exact (List.mem_append.mp hz).elim (eachL z) (eachR z)
      · intro p kp calls look
        exact .app (useL kp calls (fun z hz => look z (List.mem_append_left _ hz)))
          (useR kp calls (fun z hz => look z (List.mem_append_right _ hz)))
  | gen _ ih =>
    obtain ⟨ys, pos, len, each, replay⟩ := ih ⟨inferInstance, first⟩
    refine ⟨ys, by simpa using pos, by simpa using len, each, ?_⟩
    intro p kp calls look
    have stable : p.rename Nat.succ = p := by
      rw [← ConversionNormal.substVarRename, Shared.closed_sub kp]
    apply F1.HasType.gen
    simpa [context, FreeHeadLowering.bottom, stable] using replay kp calls look
  | inst _ k ih =>
    obtain ⟨ys, pos, len, each, replay⟩ := ih first
    exact ⟨ys, pos, len, each, fun kp calls use => .inst (replay kp calls use) k⟩
  | conv _ cv k ih =>
    obtain ⟨ys, pos, len, each, replay⟩ := ih first
    exact ⟨ys, pos, len, each, fun kp calls use => .conv (replay kp calls use) cv k⟩

/-- A full reduct derivation needs one closed request per bare occurrence.
If a single call-compatible declaration serves these requests, it retypes the
original program with its trailing arguments, at the same result type. -/
private theorem marked_requests (r : Reads n b Term.identity d vs t xs) (first : F1.FirstContext d) :
    ∃ ys : List Ty, ys = bareRequests 0 b xs ∧ ys.length = count 0 b ∧ (∀ a ∈ ys, F1.HasType [] [] Term.identity a) ∧
      ∀ {p}, F1.HasType [] [] Term.identity p → Calls p → (∀ a ∈ ys, Serves p a) →
        F1.HasType d (context n) (Splice.apps (.app (.lam b) Term.identity) vs) t := by
  induction r with
  | root body =>
    obtain ⟨ys, pos, len, each, replay⟩ := filtered_body body first
    refine ⟨ys, pos, len, each, ?_⟩
    intro p prod calls look
    exact .app (.lam (Shared.closed_kind (F1.Boundary.typing_is_proper prod))
      (replay (F1.Boundary.typing_is_proper prod) calls look)) (identity_at prod)
  | app _ hv ih =>
    obtain ⟨ys, pos, len, each, replay⟩ := ih first
    exact ⟨ys,pos,len,each,fun prod calls look => by
      simpa [Splice.apps,List.foldl_append] using F1.HasType.app (replay prod calls look) hv⟩
  | gen _ ih =>
    obtain ⟨ys, pos, len, each, replay⟩ := ih ⟨inferInstance,first⟩
    refine ⟨ys,pos,len,each,?_⟩
    intro p prod calls look
    apply F1.HasType.gen
    simpa [context, FreeHeadLowering.bottom] using replay prod calls look
  | inst _ k ih =>
    obtain ⟨ys, pos, len, each, replay⟩ := ih first
    exact ⟨ys,pos,len,each,fun prod calls look => .inst (replay prod calls look) k⟩
  | conv _ cv k ih =>
    obtain ⟨ys, pos, len, each, replay⟩ := ih first
    exact ⟨ys,pos,len,each,fun prod calls look => .conv (replay prod calls look) cv k⟩

/-- Reading the left-to-right list of a marked derivation gives one actual,
closed identity type per bare occurrence. Serving those entries suffices
when the declaration also acts as identity at each applied occurrence. -/
theorem requests (r : Reads n b Term.identity d vs t xs) (first : F1.FirstContext d) :
    let ys := bareRequests 0 b xs
    ys.length = count 0 b ∧ (∀ a ∈ ys, F1.HasType [] [] Term.identity a) ∧
      ∀ {p}, F1.HasType [] [] Term.identity p → Calls p → (∀ a ∈ ys, Serves p a) →
        F1.HasType d (context n) (Splice.apps (.app (.lam b) Term.identity) vs) t := by
  obtain ⟨_, rfl, rest⟩ := marked_requests r first
  exact rest

/-- Exact reconstruction requires a common Fω declaration only for the
bare requests of some actual reduct typing. Applied occurrences impose no
further compatibility test, even if their original requested types conflict. -/
theorem exact_iff (first : F1.FirstContext d) :
    F1.HasType d (context n) (Splice.apps (.app (.lam b) Term.identity) vs) t ↔
      ∃ xs, Reads n b Term.identity d vs t xs ∧
        CriticalAlignment.ClosedCommon Term.identity (bareRequests 0 b xs) := by
  constructor
  · intro h
    obtain ⟨xs, read, p, prod, uses⟩ := (CriticalDemands.original_iff first).mp h
    exact ⟨xs, read, p, F1.Embedding.hasType_embed (move_identity prod),
      fun a ha => F1.Embedding.hasType_embed (uses a (keep_subset _ xs a ha))⟩
  · rintro ⟨xs, read, q, source, bare⟩
    obtain ⟨_, each, replay⟩ := requests read first
    let ys := bareRequests 0 b xs
    obtain ⟨p, prod, uses, calls⟩ := finite_bare source ys.get
      (fun i => F1.Boundary.typing_is_proper (each _ (List.get_mem ys i)))
      (fun i => bare _ (List.get_mem ys i))
    apply replay prod calls
    intro a ha
    obtain ⟨i, rfl⟩ := List.get_of_mem (l := ys) ha
    exact uses i

/-- At most one bare occurrence suffices for the exact result to survive
head expansion in the uniform outer context. All other occurrences may call x. -/
theorem restore (first : F1.FirstContext d) (bound : count 0 b ≤ 1)
    (typed : F1.HasType d (context n) (Splice.apps (Subject.inst b Term.identity) vs) t) :
    F1.HasType d (context n) (Splice.apps (.app (.lam b) Term.identity) vs) t := by
  obtain ⟨_,r⟩ := requests_of_reduct typed
  obtain ⟨ys, pos, len, each, replay⟩ := marked_requests r first
  have small := len ▸ bound
  cases ys with
  | nil =>
    obtain ⟨p,prod,_,calls⟩ := one_bare F1.polymorphicIdentity
    exact replay prod calls (by simp)
  | cons a rest =>
    cases rest with
    | nil =>
      obtain ⟨p,prod,read,calls⟩ := one_bare (each a (by simp))
      exact replay prod calls (by simpa using read)
    | cons b rest => simp at small

/-- A critical head supplied by I therefore has at least two bare uses,
however many other occurrences call the variable. -/
theorem critical_two_bare (c : CriticalHead.Critical (Splice.apps (.app (.lam b) Term.identity) vs)) :
    2 ≤ count 0 b := by
  apply Classical.byContradiction
  intro small
  have step := CriticalHead.beta_spine (Step.beta b Term.identity) vs
  obtain ⟨t, typed⟩ := CriticalHead.common_context (c.smaller _ (.step step)) (Nat.le_refl _)
  have wf : WellFormed [] (context (SingleRedex.freeWidth (Splice.apps (inst b Term.identity) vs))) := by
    intro z hz
    have val := (List.mem_replicate.mp hz).2
    subst z
    exact .all (.var rfl)
  exact c.fails ⟨[],_,t,trivial,wf,restore trivial (by omega) typed⟩

end FrontierResearch.Lowering.BareIdentity
