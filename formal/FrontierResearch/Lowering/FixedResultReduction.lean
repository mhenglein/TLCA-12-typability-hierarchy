import FrontierResearch.Lowering.ObserverVariable
import FrontierResearch.Lowering.Subject

/-! The whole collapse question reduces to closed one-step expansions of
the first projection at a single fixed source type. -/
namespace FrontierResearch.Lowering.FixedResultReduction

open Problem5 Problem5.Omega ObserverVariable

/-- The same capture-avoiding root contraction used for general subject reduction. -/
abbrev rootBeta := Subject.rootBeta

/-- The unused argument can contain an arbitrary computation. -/
def wrap (arg : Term) : Term := .app (.lam K) arg

theorem wrap_step (arg : Term) : rootBeta (wrap arg) = some K := rfl

/-- Add one term binder for every assumption, starting with the nearest one. -/
def abstractTerm : Nat → Term → Term
  | 0, m => m
  | n+1, m => abstractTerm n (.lam m)

private theorem abstract_typing (h : HasType d g m a)
    (wf : ∀ t ∈ g, HasKind d t .star) :
    ∃ b, HasType d [] (abstractTerm g.length m) b := by
  induction g generalizing m a with
  | nil => exact ⟨_, h⟩
  | cons t ts ih =>
    exact ih (HasType.lam (wf t (by simp)) h) (fun u hu => wf u (by simp [hu]))

private theorem close_kinds (h : HasType d [] m a) : ∃ b, HasType [] [] m b := by
  induction d generalizing a with
  | nil => exact ⟨_, h⟩
  | cons k ks ih => exact ih (HasType.gen (k := k) (g := []) h)

/-- Any open Fω-typable term closes by term abstractions alone.
Implicit type generalizations do not alter the subject. -/
theorem close_open (h : Omega.Typable m) :
    ∃ n a, HasType [] [] (abstractTerm n m) a := by
  obtain ⟨d, g, a, wf, ht⟩ := h
  obtain ⟨b, hb⟩ := abstract_typing ht wf
  exact ⟨g.length, close_kinds hb⟩

private inductive Child : Term → Term → Prop where
  | body (m : Term) : Child m (.lam m)
  | function (f u : Term) : Child f (.app f u)
  | argument (f u : Term) : Child u (.app f u)

private theorem child_of_derivation (h : F1.HasType d g m a) :
    F1.FirstContext d → (∀ t ∈ g, F1.HasKind d t .star) →
    ∀ {u}, Child u m → F1.Typable u := by
  induction h with
  | var => intro _ _ _ child; cases child
  | lam hk hb ih =>
    intro hd wf u child
    cases child
    refine ⟨_, _, _, hd, ?_, hb⟩
    intro t mem
    rcases List.mem_cons.mp mem with rfl | tail
    · exact hk
    · exact wf _ tail
  | app hf hu _ _ =>
    intro hd wf u child
    cases child with
    | function => exact ⟨_, _, _, hd, wf, hf⟩
    | argument => exact ⟨_, _, _, hd, wf, hu⟩
  | @gen k d g m b fk hb ih =>
    intro hd wf u child
    apply ih ⟨fk, hd⟩ _ child
    intro t mem
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp mem
    exact Inhabitation.kind_rename_succ (wf v hv)
  | inst _ _ ih => exact ih
  | conv _ _ _ ih => exact ih

private theorem child_typable (h : F1.Typable m) (c : Child u m) : F1.Typable u := by
  obtain ⟨_, _, _, hd, wf, ht⟩ := h
  exact child_of_derivation ht hd wf c

/-- An application typing includes a typing of its argument, even if the
outer derivation uses implicit type rules. -/
theorem argument_typable (h : F1.Typable (.app f u)) : F1.Typable u :=
  child_typable h (.argument f u)

theorem function_typable (h : F1.Typable (.app f u)) : F1.Typable f :=
  child_typable h (.function f u)

theorem body_typable (h : F1.Typable (.lam b)) : F1.Typable b :=
  child_typable h (.body b)

private theorem open_binders (h : F1.Typable (abstractTerm n m)) : F1.Typable m := by
  induction n generalizing m with
  | zero => exact h
  | succ n ih => exact child_typable (ih (m := .lam m) h) (.body m)

/-- Any F₁ proof of the wrapper yields an F₁ proof of the original open
subject, even if its kind context, assumptions, and result were all changed. -/
theorem extract_open (h : F1.Typable (wrap (abstractTerm n m))) : F1.Typable m :=
  open_binders (child_typable h (.argument _ _))

/-- Test only closed source judgments of the specified type whose term
contracts at its root to the first projection in one step. -/
def ClosedTest (r : Ty) : Prop :=
  ∀ m, HasType [] [] m r → rootBeta m = some K → F1.Typable m

private theorem at_fixed (kr : ∀ a, HasType [] [a] K r) :
    (∀ m, Omega.Typable m → F1.Typable m) ↔ ClosedTest r := by
  constructor
  · intro all m hm _
    exact all m ⟨[], [], r, by simp, hm⟩
  · intro restricted m hm
    obtain ⟨n, a, ha⟩ := close_open hm
    have hw : HasType [] [] (wrap (abstractTerm n m)) r :=
      .app (.lam (LocalKinding.proper ha) (kr a)) ha
    exact extract_open (restricted _ hw (wrap_step _))

private theorem kestrel_under (a : Ty) : HasType [] [a] K W :=
  .gen (.gen (.lam (.var rfl) (.lam (.var rfl) (.var (i := 1) rfl (.var rfl)))))

/-- Wrap any closed Fω term at the ordinary first-projection declaration. -/
theorem wrap_W (h : HasType [] [] m a) : HasType [] [] (wrap m) W :=
  .app (.lam (LocalKinding.proper h) (kestrel_under a)) h

/-- The very same wrapper also has the two-observation declaration. -/
theorem wrap_S (h : HasType [] [] m a) : HasType [] [] (wrap m) S :=
  restrict_to_source (wrap_W h)

/-- The fixed source declaration uses only ordinary System F quantifiers. -/
theorem collapse_iff_W : (∀ m, Omega.Typable m → F1.Typable m) ↔ ClosedTest W :=
  at_fixed kestrel_under

/-- The same equivalence holds at the observed declaration from issue 44. -/
theorem collapse_iff_S : (∀ m, Omega.Typable m → F1.Typable m) ↔ ClosedTest S :=
  at_fixed (fun a => restrict_to_source (kestrel_under a))

end FrontierResearch.Lowering.FixedResultReduction
