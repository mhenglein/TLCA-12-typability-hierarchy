import FrontierResearch.Lowering.NormalProducer
import FrontierResearch.Lowering.Shared

/-! Basic head analysis for proper β-normal constructor types.

    A proper normal type is either visibly universal, visibly an arrow, or an
    application spine whose head is a constructor variable.  The head kind is
    recorded separately from the residual result kind.  This makes the result
    useful after a mixed substitution: a variable head stays a rigid spine,
    while a curried constant contracts every spine application. Arguments
    at any constructor kind are allowed.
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
  | applied {q j f a} : HeadSpine d i head (.arr q j) f →
      HasKind d a q → HeadSpine d i head j (.app f a)

/-- The earlier first-order spine constructor. -/
theorem HeadSpine.app (f : HeadSpine d i h (.arr .star j) t) (a : F1.HasKind d s .star) :
    HeadSpine d i h j (.app t s) := .applied f (F1.Embedding.hasKind_embed a)

theorem HeadSpine.lookup {d i h k t} (sp : HeadSpine d i h k t) :
    d[i]? = some h := by
  induction sp with
  | var look => exact look
  | applied _ _ ih => exact ih

inductive Rigid : Ty → Prop where
  | var : Rigid (.var i)
  | app : Rigid f → Rigid (.app f a)

private theorem HeadSpine.rigid {d i h k t} (hs : HeadSpine d i h k t) : Rigid t := by
  induction hs with
  | var => exact .var
  | applied _ _ ih => exact .app ih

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

theorem rigid_not_all {t : Ty} (h : Rigid t) (cv : Conv t (.all k b)) : False := by
  obtain ⟨w, left, right⟩ := convJoin cv
  have rw : Rigid w := star_rigid h left
  obtain ⟨u, eq, _⟩ := TraceLowering.star_all right
  exact rigid_no_all rw _ _ eq

/-- Reduction under a variable-headed spine never exposes an arrow. -/
theorem rigid_not_arrow (h : Rigid t) (cv : Conv t (.arr a b)) : False := by
  obtain ⟨w, left, right⟩ := convJoin cv
  have rw : Rigid w := star_rigid h left
  obtain ⟨_,_,rfl,_,_⟩ := TraceLowering.star_arrow right
  cases rw

/-! A normal arrow has either a lambda at the head or a variable-headed spine. -/
theorem omega_head_or_abs {d : List Kind} {t : Ty} {q j : Kind}
    (hn : BetaNormal t) (hk : HasKind d t (.arr q j)) :
    (∃ q b, t = .abs q b) ∨ ∃ i h, HeadSpine d i h (.arr q j) t := by
  induction hn generalizing d q j with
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
        exact Or.inr ⟨i, h, .applied sp ha⟩

/-! Proper normal types have the three outer shapes needed by the lowering
argument: universal, arrow, or variable-headed application spine. -/
theorem omega_proper_cases {d : List Kind} {t : Ty}
    (hn : BetaNormal t) (hk : HasKind d t .star) :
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
      obtain abs | spine := omega_head_or_abs hnf hf
      · obtain ⟨k, b, rfl⟩ := abs
        exact (noAbs k b rfl).elim
      · obtain ⟨i, h, sp⟩ := spine
        exact Or.inr (Or.inr ⟨i, h, .applied sp ha⟩)

theorem head_or_abs (hn : BetaNormal t) (hk : F1.HasKind d t (.arr .star j)) :
    (∃ q b, t = .abs q b) ∨ ∃ i h, HeadSpine d i h (.arr .star j) t :=
  omega_head_or_abs hn (F1.Embedding.hasKind_embed hk)

theorem normal_proper_cases (hn : BetaNormal t) (hk : F1.HasKind d t .star) :
    (∃ q b, t = .all q b) ∨ (∃ a b, t = .arr a b) ∨ ∃ i h, HeadSpine d i h .star t :=
  omega_proper_cases hn (F1.Embedding.hasKind_embed hk)

/-- A constant at any constructor kind, with one abstraction for each argument. -/
def constantAt : Kind → Ty → Ty
  | .star, t => t
  | .arr q k, t => .abs q (constantAt k t)

theorem constantAt_kind (k : Kind) (hT : F1.HasKind [] T .star) :
    HasKind d (constantAt k T) k := by
  induction k generalizing d with
  | star => exact F1.Embedding.hasKind_embed (Shared.closed_kind hT)
  | arr q k _ ih => exact .abs (ih (d := q :: d))

theorem HeadSpine.sub_constant_any (sp : HeadSpine d i h k t)
    (s : Nat → Ty) (head : s i = constantAt h T) (hT : F1.HasKind [] T .star) :
    Conv (t.subst s) (constantAt k T) := by
  induction sp with
  | var => simp only [Ty.subst, head]; exact .refl
  | @applied q j f a _ _ ih =>
    apply (Conv.app ih (.refl (a := a.subst s))).trans
    have closed := Shared.closed_omega_sub (constantAt_kind (d := []) j hT)
      (FiniteClients.oneSub (a.subst s))
    have beta : Conv (.app (.abs q (constantAt j T)) (a.subst s))
        (instantiate (constantAt j T) (a.subst s)) := .beta
    change instantiate (constantAt j T) (a.subst s) = constantAt j T at closed
    rw [closed] at beta
    exact beta

theorem HeadSpine.sub_constant_any_proper (sp : HeadSpine d i h .star t)
    (s : Nat → Ty) (head : s i = constantAt h T) (hT : F1.HasKind [] T .star) :
    Conv (t.subst s) T := sp.sub_constant_any s head hT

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

private theorem constant_first (k : Kind) (hk : F1.FirstKind k) (T : Ty) :
    constantAt k T = firstConstant k T := by
  induction k with
  | star => rfl
  | arr q k _ ih =>
    cases q with
    | star => exact congrArg (Ty.abs .star) (ih ⟨by simpa [F1.firstKind] using hk.ok⟩)
    | arr => cases hk.ok

theorem HeadSpine.firstKind (sp : HeadSpine d i h k t) (hh : F1.FirstKind h) :
    F1.FirstKind k := by
  induction sp with
  | var => exact hh
  | @applied q j f a sp _ ih =>
    cases q with
    | star => exact ⟨by simpa [F1.firstKind] using ih.ok⟩
    | arr => cases ih.ok

theorem HeadSpine.sub_constant (sp : HeadSpine d i h k t) (s : Nat → Ty)
    (head : s i = firstConstant h T) (hT : F1.HasKind [] T .star) (hh : F1.FirstKind h) :
    Conv (t.subst s) (firstConstant k T) := by
  rw [← constant_first h hh] at head
  rw [← constant_first k (sp.firstKind hh)]
  exact sp.sub_constant_any s head hT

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
  | applied _ _ ih => exact .app ih

/-- A variable-headed spine cannot convert to an outer universal after a
variable substitution. -/
theorem HeadSpine.sub_variable_not_all {d i h k t j} (sp : HeadSpine d i h k t)
    (s : Nat → Ty) (head : s i = .var j)
    (cv : Conv (t.subst s) (.all q b)) : False :=
  rigid_not_all (sp.sub_variable s head) cv

end FrontierResearch.Lowering.LookupHeads
