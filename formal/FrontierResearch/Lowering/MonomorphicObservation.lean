import FrontierResearch.Lowering.UnaryProbe

/-! The positive monomorphic observation result for Q036.

The recognized fragment consists of closed unary constructors whose normal form
is `λX.t`, where `t` is an arrow tree with leaves only `X`.  Applying such a
constructor to `U = ∀A.A → A` replaces every leaf by a universal.  Since `U`
starts with `∀` and arrow constructors are injective, this replacement is
syntactically injective on normal trees.  The second theorem below lifts this
normal-form argument to raw constructors, including beta-redexes, by requiring
only a conversion to a recognized normal form.
-/

namespace FrontierResearch
namespace Lowering
namespace MonomorphicObservation

open Problem5 Problem5.Omega ConversionCore ConversionNormal

private abbrev unary : Kind := Finite.unaryKind

/-! A normal monomorphic body.  The only free constructor variable is `X`, at
index zero under the outer type lambda. -/
inductive ArrowTree : Ty → Prop where
  | var : ArrowTree (.var 0)
  | arr : ArrowTree a → ArrowTree b → ArrowTree (.arr a b)

def unitInput : Ty := Rigid.unitTy

def fill (t : Ty) : Ty := instantiate t unitInput

/-! An executable external reader for the normal observed tree.  It returns
the source leaf `X` at `U`, and recurses through arrows. -/
def read : Ty → Option Ty
  | .all .star (.arr (.var 0) (.var 0)) => some (.var 0)
  | .arr a b =>
      match read a, read b with
      | some a', some b' => some (.arr a' b')
      | _, _ => none
  | _ => none

theorem read_fill {t : Ty} (h : ArrowTree t) :
    read (fill t) = some t := by
  induction h with
  | var => rfl
  | arr ha hb ia ib =>
      change read (Ty.arr (fill _) (fill _)) = _
      simp [read, ia, ib]

/-! `ForallFree` is a raw-syntax condition, not a normal-form condition.  It
allows constructor lambdas and applications, but excludes every universal
constructor node. -/
def ForallFree : Ty → Prop
  | .var _ => True
  | .arr a b => ForallFree a ∧ ForallFree b
  | .all _ _ => False
  | .abs _ b => ForallFree b
  | .app f a => ForallFree f ∧ ForallFree a

def ClosedArrowConstructor (g : Ty) : Prop :=
  ∃ t, ArrowTree t ∧ HasKind [] g unary ∧ Conv g (.abs .star t)

theorem arrowTree_kind {t : Ty} (h : ArrowTree t) :
    HasKind [.star] t .star := by
  induction h with
  | var => exact .var rfl
  | arr ha hb ia ib => exact .arr ia ib

theorem constructor_kind {t : Ty} (h : ArrowTree t) :
    HasKind [] (.abs .star t) unary :=
  .abs (arrowTree_kind h)

theorem unitInput_kind : HasKind [] unitInput .star := by
  exact .all (.arr (.var rfl) (.var rfl))

theorem unitInput_normal : BetaNormal unitInput := by
  exact .all (.arr .var .var)

theorem forallFree_rename {t : Ty} (h : ForallFree t) (r : Nat → Nat) :
    ForallFree (t.rename r) := by
  induction t generalizing r with
  | var => trivial
  | arr a b ia ib => exact ⟨ia h.1 r, ib h.2 r⟩
  | all k b ih => exact False.elim h
  | abs k b ih => exact ih h (upRen r)
  | app f a ihf iha => exact ⟨ihf h.1 r, iha h.2 r⟩

theorem forallFree_subst {t : Ty} {s : Nat → Ty}
    (ht : ForallFree t) (hs : ∀ i, ForallFree (s i)) :
    ForallFree (t.subst s) := by
  induction t generalizing s with
  | var i => exact hs i
  | arr a b ia ib => exact ⟨ia ht.1 hs, ib ht.2 hs⟩
  | all k b ih => exact False.elim ht
  | abs k b ih =>
      change ForallFree b at ht
      exact ih ht (by
        intro i
        cases i with
        | zero => trivial
        | succ i => exact forallFree_rename (hs i) Nat.succ)
  | app f a ihf iha => exact ⟨ihf ht.1 hs, iha ht.2 hs⟩

theorem forallFree_par {t u : Ty} (h : Par t u) :
    ForallFree t → ForallFree u := by
  induction h with
  | var => intro; trivial
  | arr _ _ ihf iha =>
      intro h
      exact ⟨ihf h.1, iha h.2⟩
  | all _ ih => intro h; exact False.elim h
  | abs _ ih => intro h; exact ih h
  | app _ _ ihf iha =>
      intro h
      exact ⟨ihf h.1, iha h.2⟩
  | beta hb ha ihb iha =>
      intro h
      have body : ForallFree _ := h.1
      have arg : ForallFree _ := h.2
      exact forallFree_subst (ihb body) (fun i => by
        cases i with
        | zero => exact iha arg
        | succ i => trivial)

theorem forallFree_star {t u : Ty} (h : Star t u) :
    ForallFree t → ForallFree u := by
  induction h with
  | refl => intro h; exact h
  | tail _ step ih => intro h; exact forallFree_par step (ih h)

theorem forallFree_normal_of_conv {t n : Ty} (ht : ForallFree t)
    (hn : BetaNormal n) (h : Conv t n) : ForallFree n := by
  obtain ⟨z, l, r⟩ := convJoin h
  have hz := forallFree_star l ht
  have eq : z = n := normalStarEq hn r
  exact eq ▸ hz

def ProperOnly (d : List Kind) : Prop :=
  ∀ {i : Nat} {k : Kind}, d[i]? = some k → k = Kind.star

private theorem properEmpty : ProperOnly [] := by
  unfold ProperOnly
  intro i k h
  simp at h

private theorem properStar : ProperOnly [.star] := by
  unfold ProperOnly
  intro i k h
  cases i with
  | zero => exact (Option.some.inj h).symm
  | succ i => simp at h

theorem normal_function_head (hd : ProperOnly d)
    (hk : HasKind d t (.arr q k)) (hn : BetaNormal t) :
    ∃ b, t = .abs q b := by
  unfold ProperOnly at hd
  induction t generalizing q k with
  | var i =>
      cases hk with
      | var look => cases hd look
  | abs _ b _ =>
      cases hk
      exact ⟨b, rfl⟩
  | arr => cases hk
  | all => cases hk
  | app f a ih _ =>
      cases hk with
      | app hf _ =>
          cases hn with
          | app nf _ no =>
              obtain ⟨b, hit⟩ := ih hf nf
              exact False.elim (no _ b hit)

theorem normal_arrow_body {b : Ty} (hk : HasKind [.star] b .star)
    (hn : BetaNormal b) (hf : ForallFree b) : ArrowTree b := by
  cases b with
  | var i =>
      cases hk with
      | var look =>
          cases i with
          | zero => exact .var
          | succ i => simp at look
  | arr a b =>
      cases hk with
      | arr ha hb =>
          cases hn with
          | arr hna hnb =>
              exact .arr (normal_arrow_body ha hna hf.1)
                (normal_arrow_body hb hnb hf.2)
  | all k b => simp [ForallFree] at hf
  | abs k b => cases hk
  | app f a =>
      cases hk with
      | app hfun harg =>
          cases hn with
          | app hnf hna no =>
              obtain ⟨b, hit⟩ := normal_function_head properStar hfun hnf
              exact False.elim (no _ b hit)

theorem star_preserves_kind {a b : Ty} (h : Star a b) (ha : HasKind d a k) :
    HasKind d b k := by
  induction h generalizing d k with
  | refl => exact ha
  | tail _ step ih => exact LocalKinding.par_kind step (ih ha)

theorem conv_preserves_normal_kind (h : Conv a b) (hb : BetaNormal b)
    (ha : HasKind d a k) :
    HasKind d b k := by
  obtain ⟨z, l, r⟩ := convJoin h
  have hz := star_preserves_kind l ha
  have eq : z = b := normalStarEq hb r
  exact eq ▸ hz

/-- Every closed well-kinded forall-free unary constructor is recognized by the
normal-form grammar above.  This is the raw-term form of the positive result:
beta-redexes are allowed in `g`, but its normal form has only `X` and arrows. -/
theorem forallFree_closed_arrow {g : Ty} (hk : HasKind [] g unary)
    (hf : ForallFree g) : ClosedArrowConstructor g := by
  have red' : Red unary (g.subst Ty.var) :=
    fundamental hk (s := Ty.var) (rs := by
      intro i k h
      simp at h)
  have red : Red unary g := by
    rw [tyIdentity g] at red'
    exact red'
  obtain ⟨n, hn, hgn⟩ := redWeak red
  have hnk : HasKind [] n unary := conv_preserves_normal_kind hgn hn hk
  have hnf : ForallFree n := forallFree_normal_of_conv hf hn hgn
  obtain ⟨b, eq⟩ := normal_function_head properEmpty hnk hn
  have hbkind : HasKind [.star] b .star := by
    rw [eq] at hnk
    cases hnk
    assumption
  have hbn : BetaNormal b := by
    rw [eq] at hn
    cases hn
    assumption
  have hbf : ForallFree b := by
    simpa [ForallFree, eq] using hnf
  refine ⟨b, normal_arrow_body hbkind hbn hbf, hk, ?_⟩
  simpa [eq] using hgn

theorem fill_normal {t : Ty} (h : ArrowTree t) : BetaNormal (fill t) := by
  induction h with
  | var => exact unitInput_normal
  | arr ha hb ia ib => exact .arr ia ib

theorem fill_injective {t s : Ty} (ht : ArrowTree t) (hs : ArrowTree s)
    (h : fill t = fill s) : t = s := by
  induction ht generalizing s with
  | var =>
      cases hs with
      | var => rfl
      | arr hs₁ hs₂ =>
          change unitInput = Ty.arr (fill _) (fill _) at h
          simp [unitInput, Rigid.unitTy] at h
  | arr ht₁ ht₂ ih₁ ih₂ =>
      cases hs with
      | var =>
          change Ty.arr (fill _) (fill _) = unitInput at h
          simp [unitInput, Rigid.unitTy] at h
      | arr hs₁ hs₂ =>
          change Ty.arr (fill _) (fill _) = Ty.arr (fill _) (fill _) at h
          injection h with h₁ h₂
          cases ih₁ hs₁ h₁
          cases ih₂ hs₂ h₂
          rfl

theorem fill_conv_reflect {t s : Ty} (ht : ArrowTree t) (hs : ArrowTree s)
    (h : Conv (fill t) (fill s)) : fill t = fill s := by
  obtain ⟨z, l, r⟩ := convJoin h
  have hl := normalStarEq (fill_normal ht) l
  have hr := normalStarEq (fill_normal hs) r
  exact hl.symm.trans hr

/-- On normal arrow trees, observing at `U` reflects and preserves conversion. -/
theorem arrow_tree_apply_iff {t s : Ty} (ht : ArrowTree t) (hs : ArrowTree s) :
    Conv (.app (.abs .star t) unitInput)
        (.app (.abs .star s) unitInput) ↔
      Conv (.abs .star t) (.abs .star s) := by
  constructor
  · intro h
    have observed : Conv (fill t) (fill s) := by
      have left : Conv (.app (.abs .star t) unitInput) (fill t) := .beta
      have right : Conv (.app (.abs .star s) unitInput) (fill s) := .beta
      exact left.sym.trans (h.trans right)
    have equal : fill t = fill s := fill_conv_reflect ht hs observed
    have trees : t = s := fill_injective ht hs equal
    cases trees
    exact .refl
  · intro h
    exact .app h .refl

/-- The same equivalence for raw constructors that may contain beta-redexes.
The premises state the exact recognition fragment: each constructor is closed,
well-kinded at unary kind, and converts to an arrow-tree normal form. -/
theorem closed_arrow_observation_iff {g j : Ty}
    (hg : ClosedArrowConstructor g) (hj : ClosedArrowConstructor j) :
    Conv (.app g unitInput) (.app j unitInput) ↔ Conv g j := by
  rcases hg with ⟨t, ht, _, hgt⟩
  rcases hj with ⟨s, hs, _, hjs⟩
  constructor
  · intro h
    have observed :
        Conv (.app (.abs .star t) unitInput)
          (.app (.abs .star s) unitInput) := by
      exact (Conv.app hgt .refl).sym.trans
        (h.trans (Conv.app hjs .refl))
    have normal := (arrow_tree_apply_iff ht hs).mp observed
    exact hgt.trans (normal.trans hjs.sym)
  · intro h
    exact Conv.app h .refl

/-! Concrete checks.  The first constructor contains a genuine internal beta
redex.  The second pair has asymmetric normal arrow bodies. -/

def internalRedex : Ty :=
  .abs .star (.app (.abs .star (.var 0)) (.var 0))

def identityConstructor : Ty := .abs .star (.var 0)

def doubleArrowConstructor : Ty :=
  .abs .star (.arr (.var 0) (.var 0))

theorem internalRedex_kind : HasKind [] internalRedex unary := by
  have body : HasKind [.star]
      (.app (.abs .star (.var 0)) (.var 0)) .star :=
    .app (.abs (.var rfl)) (.var rfl)
  exact .abs body

theorem internalRedex_normalizes : Conv internalRedex identityConstructor := by
  unfold internalRedex identityConstructor
  exact .abs .beta

theorem internalRedex_is_recognized : ClosedArrowConstructor internalRedex := by
  apply forallFree_closed_arrow internalRedex_kind
  simp [ForallFree, internalRedex]

theorem identity_is_recognized : ClosedArrowConstructor identityConstructor := by
  refine ⟨.var 0, .var, ?_, .refl⟩
  exact .abs (.var rfl)

theorem doubleArrow_is_recognized : ClosedArrowConstructor doubleArrowConstructor := by
  refine ⟨.arr (.var 0) (.var 0), .arr .var .var, ?_, .refl⟩
  exact .abs (.arr (.var rfl) (.var rfl))

theorem internalRedex_observation :
    Conv (.app internalRedex unitInput)
      (.app identityConstructor unitInput) := by
  exact (closed_arrow_observation_iff internalRedex_is_recognized
    identity_is_recognized).mpr internalRedex_normalizes

theorem asymmetric_not_convertible :
    ¬ Conv identityConstructor doubleArrowConstructor := by
  intro h
  obtain ⟨z, l, r⟩ := convJoin h
  have hl := normalStarEq (BetaNormal.abs .var) l
  have hr := normalStarEq (BetaNormal.abs (.arr .var .var)) r
  have ne : identityConstructor ≠ doubleArrowConstructor := by
    simp [identityConstructor, doubleArrowConstructor]
  exact ne (hl.symm.trans hr)

theorem asymmetric_observation_not_convertible :
    ¬ Conv (.app identityConstructor unitInput)
      (.app doubleArrowConstructor unitInput) := by
  intro h
  apply asymmetric_not_convertible
  exact (arrow_tree_apply_iff (.var) (.arr .var .var)).mp h

end MonomorphicObservation
end Lowering
end FrontierResearch
