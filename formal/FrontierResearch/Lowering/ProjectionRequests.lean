import FrontierResearch.Lowering.CriticalAlignment
import FrontierResearch.Lowering.ProjectionDemands

/-! Read only the demands at unexpanded occurrences of the first projection. -/
namespace FrontierResearch.Lowering.ProjectionRequests

open Problem5 Problem5.Omega Subject SubjectPreservation CriticalDemands LinearExpansion

private abbrev K := Term.kestrel

/-- A partial replacement of a marked variable by the closed term K.
Unmarked variables and all term binders keep their original indices. -/
private inductive Partial : Nat → Term → Term → Prop where
  | var (i) : Partial k (.var i) (.var i)
  | copy : Partial k (.var k) Term.kestrel
  | app : Partial k f l → Partial k v w → Partial k (.app f v) (.app l w)
  | lam : Partial (k+1) b c → Partial k (.lam b) (.lam c)

private theorem same_fill (rel : Partial k b c) :
    Subject.subst (eraseSub k K) c = Subject.subst (eraseSub k K) b := by
  induction rel with
  | var => rfl
  | copy => simp [Subject.subst, K, Term.kestrel, Subject.lift, Subject.rename, eraseSub]
  | app _ _ hf hv => simp [Subject.subst, hf, hv]
  | lam _ ih =>
    simp only [Subject.subst, eraseSub_lift]
    exact congrArg Term.lam ih

private theorem same_reduct (rel : Partial 0 b c) :
    Subject.inst c K = Subject.inst b K := by
  simpa [Subject.inst,eraseSub_zero] using same_fill rel

private theorem in_context (typed : F1.HasType [] [] K p) : F1.HasType d g K p := by
  have general := CriticalHead.empty_to_kinds (n := 0) (d := d) typed
  exact (by simpa [Subject.rename_id] using typing_rename general id (g' := g) (by simp))

private theorem closed_K (h : F1.HasType [] g K p) : F1.HasType [] [] K p := by
  simpa using FixedOperator.take_context h (n := 0) (by decide)

/-- Partial replacement also preserves a body's exact result in the original
direction. A marked occurrence uses the actual type of K supplied at x. -/
private theorem copy_in (h : F1.HasType d g b t) (rel : Partial k b c)
    (prod : F1.HasType [] [] K p) (slot : g[k]? = some p) : F1.HasType d g c t := by
  induction h generalizing k c with
  | var look hk =>
    cases rel with
    | var => exact .var look hk
    | copy => rw [slot] at look; cases look; exact in_context prod
  | lam hk hb ih =>
    cases rel with | lam sub => exact .lam hk (ih sub slot)
  | app hf hv ihf ihv =>
    cases rel with | app left right => exact .app (ihf left slot) (ihv right slot)
  | gen _ ih =>
    apply F1.HasType.gen
    apply ih rel
    have stable : p.rename Nat.succ = p := by
      rw [← ConversionNormal.substVarRename, Shared.closed_sub (F1.Boundary.typing_is_proper prod)]
    simp [List.getElem?_map,slot,stable]
  | inst _ hk ih => exact .inst (ih rel slot) hk
  | conv _ cv hk ih => exact .conv (ih rel slot) cv hk

/-- Rebuild all trailing term and type operations after changing the body
under one fixed declaration. -/
private theorem replay (r : Reads n b K d vs t xs) (first : F1.FirstContext d)
    (prod : F1.HasType [] [] K p) (uses : ∀ a ∈ xs, Serves p a)
    (changeBody : ∀ {e s}, F1.HasType e (p :: context n) b s → F1.HasType e (p :: context n) c s) :
    F1.HasType d (context n) (Splice.apps (.app (.lam c) K) vs) t := by
  induction r with
  | root r =>
    have body := (r.result first).2.2 (F1.Boundary.typing_is_proper prod) uses
    exact .app (.lam (F1.Boundary.typing_is_proper (in_context (d := _) (g := context n) prod)) (changeBody body))
      (in_context prod)
  | app r hv ih =>
    simpa [Splice.apps,List.foldl_append] using F1.HasType.app (ih first uses) hv
  | gen r ih =>
    apply F1.HasType.gen
    simpa [context, FreeHeadLowering.bottom] using ih ⟨inferInstance,first⟩ uses
  | inst r hk ih => exact .inst (ih first uses) hk
  | conv r cv hk ih => exact .conv (ih first uses) cv hk

private abbrev Rebuild (n : Nat) (b c : Term) :=
  ∀ {p}, F1.HasType [] [] K p → FullProjectionCalls.Calls p →
    ∀ {e s}, F1.HasType e (p :: context n) c s → F1.HasType e (p :: context n) b s

private theorem exact_of_partial (rel : Partial 0 b c) (unfolded : Rebuild n b c)
    (first : F1.FirstContext d) :
    F1.HasType d (context n) (Splice.apps (.app (.lam b) K) vs) t ↔
      ∃ xs, Reads n c K d vs t xs ∧ CriticalAlignment.ClosedCommon K xs := by
  constructor
  · intro h
    obtain ⟨xs,r,p,prod,uses⟩ := (CriticalDemands.original_iff first).mp h
    have k := closed_K prod
    apply (CriticalAlignment.kestrel_iff first).mp
    exact replay r first k uses (fun body => copy_in body rel k rfl)
  · rintro ⟨xs,r,q,src,common⟩
    have each := (r.result first).2.1
    obtain ⟨p,prod,served,calls⟩ := FullProjectionCalls.finite_bare src xs.get
      (fun i => F1.Boundary.typing_is_proper (each _ (List.get_mem xs i)))
      (fun i => common _ (List.get_mem xs i))
    apply replay r first prod _ (unfolded prod calls)
    intro a ha
    obtain ⟨i,rfl⟩ := List.get_of_mem ha
    exact served i

private theorem restore_of_partial (rel : Partial 0 b c) (unfolded : Rebuild n b c)
    (first : F1.FirstContext d) (bound : FixedOperator.occurrences 0 c ≤ 1)
    (typed : F1.HasType d (context n) (Splice.apps (Subject.inst b K) vs) t) :
    F1.HasType d (context n) (Splice.apps (.app (.lam b) K) vs) t := by
  rw [← same_reduct rel] at typed
  obtain ⟨xs, r⟩ := requests_of_reduct typed
  obtain ⟨len, each, _⟩ := r.result first
  have low := len ▸ bound
  cases xs with
  | nil =>
    have base : F1.HasType [] [] K (.arr FreeHeadLowering.bottom (.arr FreeHeadLowering.bottom FreeHeadLowering.bottom)) :=
      .lam (.all (.var rfl)) (.lam (.all (.var rfl)) (.var rfl (.all (.var rfl))))
    obtain ⟨p,prod,_,calls⟩ := FullProjectionCalls.one_bare base
    exact replay r first prod (by simp) (unfolded prod calls)
  | cons a as =>
    cases as with
    | nil =>
      obtain ⟨p,prod,serve,calls⟩ := FullProjectionCalls.one_bare (closed_K (each a (by simp)))
      exact replay r first prod (by simpa using serve) (unfolded prod calls)
    | cons => simp at low

private theorem resid_rel (k : Nat) (b : Term) : Partial k b (ProjectionDemands.residual k b) := by
  fun_induction ProjectionDemands.residual k b with
  | case1 => exact .var _
  | case2 _ _ sub => exact .lam sub
  | case3 _ _ _ left right => exact .app (.app .copy left) right
  | case4 _ _ _ _ _ left right => exact .app (.app (.var _) left) right
  | case5 _ _ _ _ left right => exact .app left right

/-- Count just the marked heads that receive zero or one term argument.
The operands of fully applied calls remain in the traversal. -/
def count (k : Nat) (b : Term) : Nat := FixedOperator.occurrences k (ProjectionDemands.residual k b)

/-- Keeping K at the full heads does not change the contractum at all. -/
theorem contract (b : Term) :
    Subject.inst (ProjectionDemands.residual 0 b) Term.kestrel = Subject.inst b Term.kestrel :=
  same_reduct (resid_rel 0 b)

private theorem rebuild (n : Nat) (b : Term) : Rebuild n b (ProjectionDemands.residual 0 b) := by
  intro p prod calls d t body
  have wf : WellFormed d (p :: context n) :=
    PolymorphicExpansion.well_cons (Shared.closed_kind (F1.Boundary.typing_is_proper prod))
      (fun _ mem => (List.mem_replicate.mp mem).2 ▸ F1.HasKind.all (.var rfl))
  exact ProjectionDemands.restore prod calls wf rfl body

/-- A fixed result survives precisely when one actual typing of the reduct
has a common closed Fω source for the requests at zero- and one-argument uses. -/
theorem exact_iff (first : F1.FirstContext d) :
    F1.HasType d (context n) (Splice.apps (.app (.lam b) Term.kestrel) vs) t ↔
      ∃ xs, Reads n (ProjectionDemands.residual 0 b) Term.kestrel d vs t xs ∧
        CriticalAlignment.ClosedCommon Term.kestrel xs :=
  exact_of_partial (resid_rel 0 b) (rebuild n b) first

/-- One remaining request, either bare or partial, always suffices. -/
theorem restore (first : F1.FirstContext d) (bound : count 0 b ≤ 1)
    (typed : F1.HasType d (context n) (Splice.apps (Subject.inst b Term.kestrel) vs) t) :
    F1.HasType d (context n) (Splice.apps (.app (.lam b) Term.kestrel) vs) t :=
  restore_of_partial (resid_rel 0 b) (rebuild n b) first bound typed

/-- A critical call supplied by K has at least two uses that stop before
the second argument, independently of the term's other applications. -/
theorem critical_two (c : CriticalHead.Critical (Splice.apps (.app (.lam b) Term.kestrel) vs)) :
    2 ≤ count 0 b := by
  apply Classical.byContradiction
  intro low
  have red := c.smaller _ (.step (CriticalHead.beta_spine (.beta b Term.kestrel) vs))
  obtain ⟨t, typed⟩ := CriticalHead.common_context red (Nat.le_refl _)
  exact c.fails ⟨[],_,t,trivial,fun _ mem => (List.mem_replicate.mp mem).2 ▸ F1.HasKind.all (.var rfl),
    restore trivial (by omega) typed⟩

end FrontierResearch.Lowering.ProjectionRequests
