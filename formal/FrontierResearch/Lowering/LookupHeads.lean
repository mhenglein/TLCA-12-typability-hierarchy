import FrontierResearch.Lowering.NormalProducer
import FrontierResearch.Lowering.Shared

/-! Basic head analysis for proper β-normal constructor types.

    A proper normal type is either visibly universal, visibly an arrow, or an
    application spine whose head is a constructor variable.  The head kind is
    recorded separately from the residual result kind.  This makes the result
    useful after a mixed substitution: a variable head stays a rigid spine,
    while a first-order constant head contracts every spine application to the
    same target at the residual kind.  Spine arguments are deliberately
    unrestricted apart from their proper F₁ kind.
-/
namespace FrontierResearch.Lowering.LookupHeads

open Problem5 Problem5.Omega
open ConversionCore ConversionNormal TraceLowering Shared

/-- A variable-headed type application spine.

`head` is the declaration kind before any arguments are consumed; `k` is the
current residual kind.  Keeping both indices is important when a prefix
substitution supplies a curried constant for the original declaration.
-/
inductive HeadSpine (d : List Kind) (i : Nat) (head : Kind) : Kind → Ty → Prop where
  | var (look : d[i]? = some head) : HeadSpine d i head head (.var i)
  | app {j f a} : HeadSpine d i head (.arr .star j) f →
      F1.HasKind d a .star → HeadSpine d i head j (.app f a)

theorem HeadSpine.lookup {d i h k t} (sp : HeadSpine d i h k t) :
    d[i]? = some h := by
  induction sp with
  | var look => exact look
  | app _ _ ih => exact ih

inductive Rigid : Ty → Prop where
  | var : Rigid (.var i)
  | app : Rigid f → Rigid (.app f a)

private theorem HeadSpine.rigid {d i h k t} (hs : HeadSpine d i h k t) : Rigid t := by
  induction hs with
  | var => exact .var
  | app _ _ ih => exact .app ih

private theorem rigid_no_abs (h : Rigid t) : ∀ k b, t ≠ .abs k b := by
  induction h with
  | var => intro k b e; cases e
  | app _ ih => intro k b e; cases e

private theorem rigid_no_all (h : Rigid t) : ∀ k b, t ≠ .all k b := by
  induction h with
  | var => intro k b e; cases e
  | app _ ih => intro k b e; cases e

private theorem par_rigid {t u : Ty} (h : Rigid t) (step : Par t u) : Rigid u := by
  induction h generalizing u with
  | var => cases step; exact .var
  | app h ih =>
    cases step with
    | app hf _ => exact .app (ih hf)
    | beta _ _ => exact False.elim (rigid_no_abs h _ _ rfl)

private theorem star_rigid {t u : Ty} (h : Rigid t) (steps : Star t u) : Rigid u := by
  induction steps with
  | refl => exact h
  | tail _ step ih => exact par_rigid ih step

private theorem rigid_not_all {t : Ty} (h : Rigid t) (cv : Conv t (.all k b)) : False := by
  obtain ⟨w, left, right⟩ := convJoin cv
  have rw : Rigid w := star_rigid h left
  obtain ⟨u, eq, _⟩ := TraceLowering.star_all right
  exact rigid_no_all rw _ _ eq

/-! A normal arrow has either a lambda at the head or a variable-headed spine. -/
theorem head_or_abs {d : List Kind} {t : Ty} {j : Kind}
    (hn : BetaNormal t) (hk : F1.HasKind d t (.arr .star j)) :
    (∃ q b, t = .abs q b) ∨ ∃ i h, HeadSpine d i h (.arr .star j) t := by
  induction hn generalizing d j with
  | var =>
    cases hk with
    | var look => exact Or.inr ⟨_, _, .var look⟩
  | arr _ _ => cases hk
  | all _ => cases hk
  | abs _ => exact Or.inl ⟨_, _, rfl⟩
  | app hnf _ noAbs ihf _ =>
    cases hk with
    | app hf ha =>
      obtain abs | spine := ihf hf
      · obtain ⟨k, b, rfl⟩ := abs
        exact (noAbs k b rfl).elim
      · obtain ⟨i, h, sp⟩ := spine
        exact Or.inr ⟨i, h, .app sp ha⟩

/-! Proper normal types have the three outer shapes needed by the lowering
argument: universal, arrow, or variable-headed application spine. -/
theorem normal_proper_cases {d : List Kind} {t : Ty}
    (hn : BetaNormal t) (hk : F1.HasKind d t .star) :
    (∃ q b, t = .all q b) ∨
      (∃ a b, t = .arr a b) ∨
      ∃ i h, HeadSpine d i h .star t := by
  induction hn with
  | var =>
    cases hk with
    | var look => exact Or.inr (Or.inr ⟨_, _, .var look⟩)
  | arr _ _ => exact Or.inr (Or.inl ⟨_, _, rfl⟩)
  | all _ => exact Or.inl ⟨_, _, rfl⟩
  | abs _ => cases hk
  | app hnf _ noAbs ihf _ =>
    cases hk with
    | app hf ha =>
      obtain abs | spine := head_or_abs hnf hf
      · obtain ⟨k, b, rfl⟩ := abs
        exact (noAbs k b rfl).elim
      · obtain ⟨i, h, sp⟩ := spine
        exact Or.inr (Or.inr ⟨i, h, .app sp ha⟩)

/-- The curried constant with result `T` at a first-order kind. -/
def firstConstant (k : Kind) (T : Ty) : Ty :=
  match k with
  | .star => T
  | .arr .star j => .abs .star (firstConstant j T)
  | .arr (.arr _ _) _ => T

theorem firstConstant_kind {d : List Kind} {k : Kind} {T : Ty}
    (hT : F1.HasKind [] T .star) (hk : F1.FirstKind k) :
    F1.HasKind d (firstConstant k T) k := by
  induction k generalizing d with
  | star => exact Shared.closed_kind hT
  | arr dom cod ihdom ihcod =>
    cases dom with
    | star =>
      have hcod : F1.FirstKind cod := ⟨by simpa [F1.firstKind] using hk.ok⟩
      exact .abs (ihcod (d := .star :: d) hcod)
    | arr _ _ => cases hk.ok

/-! A constant body is closed, so each application contracts without any
assumption on the argument. -/
private theorem firstConstant_app {j : Kind} {T a : Ty}
    (hT : F1.HasKind [] T .star) (hj : F1.FirstKind j) :
    Conv (.app (firstConstant (.arr .star j) T) a) (firstConstant j T) := by
  have bodyKind : HasKind [] (firstConstant j T) j :=
    F1.Embedding.hasKind_embed (firstConstant_kind (d := []) hT hj)
  have eq : instantiate (firstConstant j T) a = firstConstant j T := by
    unfold instantiate
    exact Shared.closed_omega_sub bodyKind _
  change Conv (.app (.abs .star (firstConstant j T)) a) (firstConstant j T)
  have beta : Conv (.app (.abs .star (firstConstant j T)) a)
      (instantiate (firstConstant j T) a) := .beta
  rw [eq] at beta
  exact beta

theorem HeadSpine.firstKind {d i h k t} (sp : HeadSpine d i h k t)
    (hh : F1.FirstKind h) : F1.FirstKind k := by
  revert hh
  induction sp with
  | var => intro hh; exact hh
  | app _ _ ih =>
    intro hh
    have hk : F1.FirstKind (.arr .star _) := ih hh
    exact ⟨by simpa [F1.firstKind] using hk.ok⟩

/-- Replacing the original head by its curried first-order constant reduces the
whole spine to the same constant at its residual kind.  The argument types are
only required by the source spine; they need not be closed or normal. -/
theorem HeadSpine.sub_constant {d i h k t T} (sp : HeadSpine d i h k t)
    (s : Nat → Ty) (head : s i = firstConstant h T)
    (hT : F1.HasKind [] T .star) (hh : F1.FirstKind h) :
    Conv (t.subst s) (firstConstant k T) := by
  induction sp generalizing s with
  | var look =>
    simpa [Ty.subst, head] using
      (Conv.refl : Conv (firstConstant h T) (firstConstant h T))
  | app sp _ ih =>
    have ih' := ih s head
    have hsp : F1.FirstKind (.arr .star _) := sp.firstKind hh
    have hj : F1.FirstKind _ := ⟨by simpa [F1.firstKind] using hsp.ok⟩
    exact (Conv.app ih' (.refl)).trans (firstConstant_app hT hj)

theorem HeadSpine.sub_constant_proper {d i h t T} (sp : HeadSpine d i h .star t)
    (s : Nat → Ty) (head : s i = firstConstant h T)
    (hT : F1.HasKind [] T .star) (hh : F1.FirstKind h) :
    Conv (t.subst s) T := by
  simpa [firstConstant] using sp.sub_constant s head hT hh

/-- Replacing the head by a variable preserves a rigid spine. -/
theorem HeadSpine.sub_variable {d i h k t j} (sp : HeadSpine d i h k t)
    (s : Nat → Ty) (head : s i = .var j) : Rigid (t.subst s) := by
  induction sp with
  | var look =>
    simpa [Ty.subst, head] using (Rigid.var (i := j))
  | app _ _ ih => exact .app ih

/-- A variable-headed spine cannot convert to an outer universal after a
variable substitution. -/
theorem HeadSpine.sub_variable_not_all {d i h k t j} (sp : HeadSpine d i h k t)
    (s : Nat → Ty) (head : s i = .var j)
    (cv : Conv (t.subst s) (.all q b)) : False :=
  rigid_not_all (sp.sub_variable s head) cv

end FrontierResearch.Lowering.LookupHeads
