import FrontierResearch.Lowering.FixedResultReduction
import FrontierResearch.Lowering.SubjectPreservation
import FrontierResearch.Lowering.HeadNormalization

/-! A single syntactic beta redex can encode any raw subject. Place the
polymorphic identity before each application, using one shared variable. -/
namespace FrontierResearch.Lowering.SingleRedex

open Problem5 Problem5.Omega Subject FixedResultReduction

private def rootWeight : Term → Nat
  | .lam _ => 1
  | _ => 0

/-- Count every syntactic beta-redex, including beneath lambdas and in arguments. -/
def redexes : Term → Nat
  | .var _ => 0
  | .lam m => redexes m
  | .app f u => rootWeight f + redexes f + redexes u

/-- The ambient context length required by the raw de Bruijn term. -/
def freeWidth : Term → Nat
  | .var i => i+1
  | .lam m => freeWidth m - 1
  | .app f u => max (freeWidth f) (freeWidth u)

private def bottom : Ty := .all .star (.var 0)
private theorem bottom_kind : F1.HasKind [] bottom .star := .all (.var rfl)

private theorem normal_at (m : Term) (norm : redexes m = 0) {n : Nat} (scope : freeWidth m ≤ n) :
    (∃ a, F1.HasType [] (List.replicate n bottom) m a) ∧
    (rootWeight m = 0 → ∀ a, F1.HasKind [] a .star →
      F1.HasType [] (List.replicate n bottom) m a) := by
  induction m generalizing n with
  | var i =>
    have hi : i < n := by change i + 1 ≤ n at scope; omega
    have look : (List.replicate n bottom)[i]? = some bottom := by simp [hi]
    have ht := F1.HasType.var look bottom_kind
    exact ⟨⟨bottom, ht⟩, fun _ _ hk => .inst ht hk⟩
  | lam m ih =>
    have next : freeWidth m ≤ n+1 := by simp [freeWidth] at scope; omega
    obtain ⟨a, h⟩ := (ih norm next).1
    exact ⟨⟨.arr bottom a, F1.HasType.lam bottom_kind h⟩, fun bad => by cases bad⟩
  | app f u ihf ihu =>
    have parts := Nat.max_le.mp scope
    change rootWeight f + redexes f + redexes u = 0 at norm
    have fn := (ihf (by omega) parts.1).2 (by omega)
    obtain ⟨a, arg⟩ := (ihu (by omega) parts.2).1
    have build (b : Ty) (hb : F1.HasKind [] b .star) :
        F1.HasType [] (List.replicate n bottom) (.app f u) b :=
      .app (fn (.arr a b) (.arr (F1.Boundary.typing_is_proper arg) hb)) arg
    exact ⟨⟨_, build bottom bottom_kind⟩, fun _ => build⟩

/-- Every beta-normal raw term, open or closed, admits an F₁ typing.
All initial assumptions are the single System F type ∀X.X. -/
theorem normal_typable (norm : redexes m = 0) : F1.Typable m := by
  obtain ⟨a, h⟩ := (normal_at m norm (Nat.le_refl _)).1
  refine ⟨[], _, a, trivial, ?_, h⟩
  intro t mem
  have eq : t = bottom := (List.mem_replicate.mp mem).2
  exact eq ▸ bottom_kind

/-- The guard index r stays free in the body. The renaming accounts for
the extra variable while descending through term binders. -/
def guard (r : Nat) (ren : Nat → Nat) : Term → Term
  | .var i => .var (ren i)
  | .lam b => .lam (guard (r+1) (upRen ren) b)
  | .app f u => .app (.app (.var r) (guard r ren f)) (guard r ren u)

def single (m : Term) : Term := .app (.lam (guard 0 Nat.succ m)) Term.identity

theorem guard_normal (m : Term) (r : Nat) (ren : Nat → Nat) :
    redexes (guard r ren m) = 0 := by
  induction m generalizing r ren with
  | var => rfl
  | lam b ih => exact ih _ _
  | app f u ihf ihu => simp [guard, redexes, rootWeight, ihf, ihu]

theorem exactly_one (m : Term) : redexes (single m) = 1 := by
  simp [single, redexes, rootWeight, Term.identity, guard_normal]

private theorem remove_guards (m : Term) (r : Nat) (ren out : Nat → Nat) (s : Nat → Term)
    (hr : s r = Term.identity) (hv : ∀ i, s (ren i) = .var (out i)) :
    Steps (Subject.subst s (guard r ren m)) (Subject.rename out m) := by
  induction m generalizing r ren out s with
  | var i => simpa [guard, Subject.subst, Subject.rename, hv] using Steps.refl (Term.var (out i))
  | lam m ih =>
    apply Steps.under_lam
    apply ih (r := r+1) (ren := upRen ren) (out := upRen out) (s := Subject.lift s)
    · simp [Subject.lift, hr, Term.identity, Subject.rename, upRen]
    · intro i
      cases i with
      | zero => rfl
      | succ i => simp [upRen, Subject.lift, hv, Subject.rename]
  | app f u ihf ihu =>
    simp only [guard, Subject.subst, hr, Subject.rename]
    exact .cons (.left (.beta (.var 0) _))
      ((ihf r ren out s hr hv).under_app (ihu r ren out s hr hv))

/-- Contract the root and the inserted identities to recover the identical
original term, including its original redexes. -/
theorem single_reduces (m : Term) : Steps (single m) m := by
  apply Steps.cons (.beta _ _)
  simpa [Subject.inst, Subject.rename_id] using
    remove_guards m 0 Nat.succ id (Subject.one Term.identity) rfl (fun _ => rfl)

private abbrev idType : Ty := .all .star (.arr (.var 0) (.var 0))
private theorem id_kind : HasKind d idType .star := .all (.arr (.var rfl) (.var rfl))

private theorem guard_typing (h : HasType d g m a) {ctx : List Ty} (r : Nat) (ren : Nat → Nat)
    (hr : ctx[r]? = some idType) (env : ∀ {i t}, g[i]? = some t → ctx[ren i]? = some t) :
    HasType d ctx (guard r ren m) a := by
  induction h generalizing ctx r ren with
  | var look hk => exact .var (env look) hk
  | lam hk hb ih =>
    apply HasType.lam hk
    apply ih (r := r+1) (ren := upRen ren) hr
    intro i t look
    cases i with
    | zero => exact look
    | succ i => exact env look
  | app hf hu ihf ihu =>
    have fn := ihf r ren hr env
    have arg := ihu r ren hr env
    have atArrow := HasType.inst (HasType.var hr id_kind) (LocalKinding.proper hf)
    exact .app (.app atArrow fn) arg
  | gen hb ih =>
    apply HasType.gen
    apply ih r ren (Finite.map_getElem? (Ty.rename Nat.succ) hr)
    intro i t look
    rw [List.getElem?_map] at look
    obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp look
    exact Finite.map_getElem? _ (env hv)
  | inst _ hk ih => exact .inst (ih r ren hr env) hk
  | conv _ cv hk ih => exact .conv (ih r ren hr env) cv hk

/-- The source context and result type are preserved even for open terms. -/
theorem single_source (h : HasType d g m a) : HasType d g (single m) a := by
  have identity : HasType d g Term.identity idType :=
    .gen (.lam (.var rfl) (.var rfl (.var rfl)))
  exact .app (.lam id_kind (guard_typing h 0 Nat.succ (ctx := idType :: g) rfl
    (fun {_ _} look => look))) identity

private theorem first_id_kind : F1.HasKind d idType .star := .all (.arr (.var rfl) (.var rfl))

private theorem guard_first (h : F1.HasType d g m a) {ctx : List Ty} (r : Nat) (ren : Nat → Nat)
    (hr : ctx[r]? = some idType) (env : ∀ {i t}, g[i]? = some t → ctx[ren i]? = some t) :
    F1.HasType d ctx (guard r ren m) a := by
  induction h generalizing ctx r ren with
  | var look hk => exact .var (env look) hk
  | lam hk hb ih =>
    apply F1.HasType.lam hk
    apply ih (r := r+1) (ren := upRen ren) hr
    intro i t look
    cases i with
    | zero => exact look
    | succ i => exact env look
  | app hf hu ihf ihu =>
    have fn := ihf r ren hr env
    have arg := ihu r ren hr env
    have atArrow := F1.HasType.inst (F1.HasType.var hr first_id_kind) (F1.Boundary.typing_is_proper hf)
    exact .app (.app atArrow fn) arg
  | gen hb ih =>
    apply F1.HasType.gen
    apply ih r ren (Finite.map_getElem? (Ty.rename Nat.succ) hr)
    intro i t look
    rw [List.getElem?_map] at look
    obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp look
    exact Finite.map_getElem? _ (env hv)
  | inst _ hk ih => exact .inst (ih r ren hr env) hk
  | conv _ cv hk ih => exact .conv (ih r ren hr env) cv hk

/-- The same identity declaration and the original result also work
when the original typing already belongs to F₁. -/
theorem single_first (h : F1.HasType d g m a) : F1.HasType d g (single m) a := by
  have identity : F1.HasType d g Term.identity idType :=
    .gen (.lam (.var rfl) (.var rfl (.var rfl)))
  exact .app (.lam first_id_kind (guard_first h 0 Nat.succ (ctx := idType :: g) rfl
    (fun {_ _} look => look))) identity

/-- Take one leftmost weak-head step. Evaluation stops at an outer lambda. -/
def headStep : Term → Option Term
  | .app (.lam body) arg => some (Subject.inst body arg)
  | .app f arg => (headStep f).map (.app · arg)
  | _ => none

/-- All three steps have to take place for this call to return a term. -/
def threeHead (m : Term) : Option Term := ((headStep m).bind headStep).bind headStep

/-- The hard term sits in the discarded argument. Even its size cannot
change the three head steps: open the guard, apply the identity, discard. -/
theorem three_to_first (u : Term) : threeHead (single (wrap u)) = some ObserverVariable.K := rfl

/-- Each member is closed in the source, has exactly one syntactic redex,
uses identity as its argument and evaluates to K in three head steps. -/
def FixedIdentityTest (r : Ty) : Prop :=
  ∀ body, redexes body = 0 →
    HasType [] [] (.app (.lam body) Term.identity) r →
    threeHead (.app (.lam body) Term.identity) = some ObserverVariable.K →
    F1.Typable (.app (.lam body) Term.identity)


/-- Guarding preserves and reflects F₁ typability, including for open terms. -/
theorem single_typable_iff : F1.Typable (single m) ↔ F1.Typable m := by
  constructor
  · rintro ⟨d, g, a, hd, wf, ht⟩
    exact ⟨d, g, a, hd, wf, SubjectPreservation.typing_steps ht wf (single_reduces m)⟩
  · rintro ⟨d, g, a, hd, wf, ht⟩
    exact ⟨d, g, a, hd, wf, single_first ht⟩

/-- Encode any source term in the same closed test, at both fixed result
types. An F₁ typing of the test recovers one for the original open term. -/
theorem hard_instance (hm : Omega.Typable m) : ∃ body,
    redexes body = 0 ∧
    HasType [] [] (.app (.lam body) Term.identity) ObserverVariable.W ∧
    HasType [] [] (.app (.lam body) Term.identity) ObserverVariable.S ∧
    threeHead (.app (.lam body) Term.identity) = some ObserverVariable.K ∧
    (F1.Typable (.app (.lam body) Term.identity) → F1.Typable m) := by
  obtain ⟨n, a, ha⟩ := close_open hm
  let t := wrap (abstractTerm n m)
  exact ⟨guard 0 Nat.succ t, guard_normal _ _ _, single_source (wrap_W ha),
    single_source (wrap_S ha), three_to_first _, fun hf =>
      extract_open ((single_typable_iff (m := t)).mp hf)⟩

private theorem test_of_collapse (all : ∀ m, Omega.Typable m → F1.Typable m) :
    FixedIdentityTest r := fun _ _ ht _ => all _ ⟨[], [], _, by simp, ht⟩

/-- TLCA #12 is equivalent to this single-redex test at ∀A B. A → B → A. -/
theorem collapse_iff_fixed_W :
    (∀ m, Omega.Typable m → F1.Typable m) ↔ FixedIdentityTest ObserverVariable.W := by
  refine ⟨test_of_collapse, ?_⟩
  intro test m hm
  obtain ⟨b, norm, hw, _, steps, reflect⟩ := hard_instance hm
  exact reflect (test b norm hw steps)

/-- The same test characterizes collapse at the two-observation scheme. -/
theorem collapse_iff_fixed_S :
    (∀ m, Omega.Typable m → F1.Typable m) ↔ FixedIdentityTest ObserverVariable.S := by
  refine ⟨test_of_collapse, ?_⟩
  intro test m hm
  obtain ⟨b, norm, _, hs, steps, reflect⟩ := hard_instance hm
  exact reflect (test b norm hs steps)


/-- The free-variable count also certifies closedness without consulting a typing. -/
theorem source_scope (h : HasType d g m a) : freeWidth m ≤ g.length := by
  induction h with
  | var look _ => exact (List.getElem?_eq_some_iff.mp look).1
  | lam _ _ ih =>
    simp only [List.length_cons] at ih
    simp only [freeWidth]
    omega
  | app _ _ ihf ihu => exact Nat.max_le.mpr ⟨ihf, ihu⟩
  | gen _ ih => simpa only [List.length_map] using ih
  | inst _ _ ih => exact ih
  | conv _ _ _ ih => exact ih

/-- Relocate a failure of TLCA #12, certifying raw closedness, the unique
redex, both fixed source typings and the exact head evaluation. -/
theorem relocate_counterexample (hm : Omega.Typable m) (failure : ¬ F1.Typable m) :
    ∃ body, let t := Term.app (.lam body) Term.identity
      freeWidth t = 0 ∧ redexes body = 0 ∧ redexes t = 1 ∧
      HasType [] [] t ObserverVariable.W ∧ HasType [] [] t ObserverVariable.S ∧
      threeHead t = some ObserverVariable.K ∧ ¬ F1.Typable t := by
  obtain ⟨b, norm, hw, hs, steps, reflect⟩ := hard_instance hm
  exact ⟨b, Nat.eq_zero_of_le_zero (source_scope hw), norm,
    by simp [redexes, rootWeight, Term.identity, norm],
    hw, hs, steps, fun typed => failure (reflect typed)⟩

/-- A three-step head evaluation and one syntactic redex alone cannot give
an F₁ typing. This diagnostic hides the untypable self-application. -/
theorem untypable_fast_control :
    redexes (single (wrap (.app Term.selfApp Term.selfApp))) = 1 ∧
    threeHead (single (wrap (.app Term.selfApp Term.selfApp))) = some ObserverVariable.K ∧
    ¬ F1.Typable (single (wrap (.app Term.selfApp Term.selfApp))) := by
  refine ⟨exactly_one _, three_to_first _, ?_⟩
  intro ht
  exact HeadNormalization.loop_not_typable
    (extract_open (n := 0) (single_typable_iff.mp ht))

end FrontierResearch.Lowering.SingleRedex
