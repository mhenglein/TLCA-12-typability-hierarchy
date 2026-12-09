import FrontierResearch.Lowering.ProjectionGuard

/-! Context thinning and the single fixed operator type W → W. -/
namespace FrontierResearch.Lowering.FixedOperator

open Problem5 Problem5.Omega SingleRedex FixedResultReduction ObserverVariable

/-- Remove every trailing term declaration past the free indices used by
the raw subject. This works through implicit constructor quantifiers. -/
theorem take_context (h : F1.HasType d g m a) (scope : freeWidth m ≤ n) :
    F1.HasType d (g.take n) m a := by
  induction h generalizing n with
  | @var g i a d look hk =>
    have hi : i < n := by change i+1 ≤ n at scope; omega
    exact .var (by simpa [List.getElem?_take, hi] using look) hk
  | @lam _ _ _ body _ hk _ ih =>
    have next : freeWidth body ≤ n+1 := by
      simp only [freeWidth] at scope
      omega
    exact .lam hk (ih (n := n+1) next)
  | app _ _ f u => exact .app (f (Nat.max_le.mp scope).1) (u (Nat.max_le.mp scope).2)
  | gen _ ih =>
    apply F1.HasType.gen
    simpa only [List.map_take] using ih scope
  | inst _ hk ih => exact .inst (ih scope) hk
  | conv _ cv hk ih => exact .conv (ih scope) cv hk

private theorem generalize_context (h : F1.HasType d [] m a) (first : F1.FirstContext d) :
    ∃ b, F1.HasType [] [] m b := by
  induction d generalizing a with
  | nil => exact ⟨_,h⟩
  | cons k ks ih =>
    letI : F1.FirstKind k := first.1
    exact ih (F1.HasType.gen (g := []) h) first.2

/-- On a closed raw term, existential F₁ typability always gives an
actual typing in empty term and kind contexts. Its result type may change. -/
theorem closed_first (h : F1.Typable m) (scope : freeWidth m = 0) : ∃ a, F1.HasType [] [] m a := by
  obtain ⟨d,g,a,first,_,typed⟩ := h
  exact generalize_context (by simpa using take_context typed (n := 0) (Nat.le_of_eq scope)) first

private theorem K_first (g : List Ty) : F1.HasType [] g K W :=
  .gen (.gen (.lam (.var rfl) (.lam (.var rfl) (.var (i := 1) rfl (.var rfl)))))

private theorem wrap_first (h : F1.HasType [] [] u a) : F1.HasType [] [] (wrap u) W :=
  .app (.lam (F1.Boundary.typing_is_proper h) (K_first [_])) h

/-- A canonical closed operator, with its sole shared variable bound on the
outside. It takes K as an argument only when we recover u. -/
def canonical (u : Term) := ProjectionGuard.operator (wrap u)

private abbrev Collapse := ∀ m, Omega.Typable m → F1.Typable m

/-- Every closed source typing gives this exact Fω type to the normal
non-erasing operator. The type ignores the source result a. -/
theorem canonical_source (h : HasType [] [] u a) :
    freeWidth (canonical u) = 0 ∧ redexes (canonical u) = 0 ∧
    NonErasingControl.nonErasing (canonical u) = true ∧ HasType [] [] (canonical u) (.arr W W) :=
  ⟨ProjectionGuard.operator_closed (wrap_W h), ProjectionGuard.guard_normal _ _ _,
    ProjectionGuard.operator_nonErasing _ _, ProjectionGuard.operator_source (wrap_W h)⟩

/-- Pointwise exact retyping of canonical operators. No Fω premise occurs
in this equivalence. For a closed u the original F₁ result is existential. -/
theorem canonical_first_iff (scope : freeWidth u = 0) :
    F1.HasType [] [] (canonical u) (.arr W W) ↔ F1.Typable u := by
  constructor
  · intro op
    have app : F1.Typable (ProjectionGuard.closedTest (wrap u)) :=
      ⟨[],[],W,trivial,by simp,F1.HasType.app op (K_first [])⟩
    exact extract_open (n := 0) (ProjectionGuard.closedTest_first_reflect app)
  · intro original
    obtain ⟨a,ha⟩ := closed_first original scope
    exact ProjectionGuard.operator_first (wrap_first ha)

def CanonicalExact : Prop := ∀ {u a}, HasType [] [] u a →
  F1.HasType [] [] (canonical u) (.arr W W)

/-- Only this one normal family and this one exact target judgment are
needed for the full open-term collapse question. -/
theorem collapse_iff_canonical : Collapse ↔ CanonicalExact := by
  constructor
  · intro all u a h
    exact (canonical_first_iff (Nat.eq_zero_of_le_zero (source_scope h))).mpr
      (all u ⟨[],[],a,by simp,h⟩)
  · intro test m hm
    obtain ⟨n,a,h⟩ := close_open hm
    have app : F1.Typable (ProjectionGuard.closedTest (wrap (abstractTerm n m))) :=
      ⟨[],[],W,trivial,by simp,F1.HasType.app (test h) (K_first [])⟩
    exact extract_open (ProjectionGuard.closedTest_first_reflect app)

/-- At a general normal operator p the target asks only for some typing of
p K. The exact W → W retyping above concerns canonical operators. -/
def Applications : Prop := ∀ p, freeWidth p = 0 → redexes p = 0 →
  NonErasingControl.nonErasing p = true → HasType [] [] p (.arr W W) → F1.Typable (.app p K)

theorem collapse_iff_applications : Collapse ↔ Applications := by
  constructor
  · intro all p _ _ _ h
    exact all _ ⟨[],[],W,by simp,HasType.app h K_W⟩
  · intro test m hm
    obtain ⟨n,a,h⟩ := close_open hm
    obtain ⟨sc,norm,use,op⟩ := canonical_source h
    have app := test _ sc norm use op
    exact extract_open (ProjectionGuard.closedTest_first_reflect app)

end FrontierResearch.Lowering.FixedOperator
