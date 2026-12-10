import FrontierResearch.Lowering.ExactLookup
import FrontierResearch.Lowering.PrefixWitness

/-! The converse barrier for exact lookup replay.

`ExactLookup.replay_prefix` gives the positive direction: a normalized
declaration whose leading universal kinds are all first-order can be replayed
at every exact lookup.  This file gives the matching negative invariant.

`Bad t` means that `t` is convertible to a type with a first-order prefix
followed by a higher-order universal.  The predicate is closed under raw
conversion, survives a first-order instantiation of the outer universal, and
is lifted through generalization.  Hence a first-only trace starting from a
declaration with a bad leading prefix can never reach a type that is not
convertible to any universal.

The final theorem is intentionally about one fixed declaration.  It does not
say that the term has no other F₁ declaration.
-/
namespace FrontierResearch.Lowering.PrefixObstruction

open Problem5 Problem5.Omega OmegaTrace LocalReduction
open ConversionCore ConversionNormal ConversionKeys LocalKinding LocalSubstitution
open LookupNormalForm

/-! ## A prefix witness -/

/-- Wrap a body by a list of universal binders, in outer-to-inner order. -/
def Wrap : List Kind → Ty → Ty
  | [], t => t
  | k :: ks, t => .all k (Wrap ks t)

def AllFirst : List Kind → Prop
  | [] => True
  | k :: ks => F1.FirstKind k ∧ AllFirst ks

/-- A type is bad when it is convertible to a leading first-order prefix whose
next binder has a genuinely higher-order kind.  The body is unrestricted. -/
def Bad (t : Ty) : Prop :=
  ∃ (ks : List Kind) (q : Kind) (b : Ty),
    AllFirst ks ∧ ¬ F1.FirstKind q ∧ Conv t (Wrap ks (.all q b))

private theorem wrap_all_rename (ks : List Kind) (q : Kind) (b : Ty)
    (r : Nat → Nat) :
    ∃ c, (Wrap ks (.all q b)).rename r = Wrap ks (.all q c) := by
  induction ks generalizing b r with
  | nil => exact ⟨b.rename (upRen r), rfl⟩
  | cons k ks ih =>
      obtain ⟨c, hc⟩ := ih b (r := upRen r)
      exact ⟨c, by simp only [Wrap, Ty.rename, hc]⟩

private theorem bad_rename (h : Bad t) : Bad (t.rename r) := by
  obtain ⟨ks, q, b, hk, hq, cv⟩ := h
  obtain ⟨c, hc⟩ := wrap_all_rename ks q b r
  refine ⟨ks, q, c, hk, hq, ?_⟩
  exact (ConversionNormal.convRename cv r).trans (hc ▸ .refl)

theorem Bad.conv (h : Bad t) (cv : Conv t u) : Bad u := by
  obtain ⟨ks, q, b, hk, hq, old⟩ := h
  exact ⟨ks, q, b, hk, hq, (Conv.sym cv).trans old⟩

private theorem wrap_all_subst (ks : List Kind) (q : Kind) (b : Ty)
    (s : Nat → Ty) :
    ∃ c, (Wrap ks (.all q b)).subst s = Wrap ks (.all q c) := by
  induction ks generalizing b s with
  | nil => exact ⟨b.subst (liftSub s), rfl⟩
  | cons k ks ih =>
      obtain ⟨c, hc⟩ := ih b (s := liftSub s)
      exact ⟨c, by simp only [Wrap, Ty.subst, hc]⟩

private theorem bad_inst {q : Kind} (hq : F1.FirstKind q) {b a : Ty}
    (h : Bad (.all q b)) : Bad (instantiate b a) := by
  obtain ⟨ks, r, c, hks, hr, cv⟩ := h
  cases ks with
  | nil =>
      obtain ⟨same, body⟩ := NormalInversion.all_parts cv
      exact (hr (same ▸ hq)).elim
  | cons k ks =>
      change Conv (.all q b) (.all k (Wrap ks (.all r c))) at cv
      obtain ⟨same, body⟩ := NormalInversion.all_parts cv
      have hbody := Rigid.raw_sub body (FiniteClients.oneSub a)
      obtain ⟨c', shape⟩ := wrap_all_subst ks r c (FiniteClients.oneSub a)
      refine ⟨ks, r, c', hks.2, hr, ?_⟩
      rw [shape] at hbody
      change Conv (instantiate b a) (Wrap ks (.all r c')) at hbody
      exact hbody

private theorem bad_all (q : Kind) (h : Bad t) : Bad (.all q t) := by
  cases order : F1.firstKind q with
  | true =>
    obtain ⟨ks, r, b, hks, hr, cv⟩ := h
    exact ⟨q :: ks, r, b, ⟨⟨order⟩, hks⟩, hr, .all cv⟩
  | false =>
    have high : ¬ F1.FirstKind q := by
      intro hk
      have low := hk.ok
      rw [order] at low
      cases low
    exact ⟨[], q, t, trivial, high, .refl⟩

private theorem bad_to_universal (h : Bad t) : ∃ q b, Conv t (.all q b) := by
  obtain ⟨ks, q, b, _, _, cv⟩ := h
  cases ks with
  | nil => exact ⟨q, b, cv⟩
  | cons k ks => exact ⟨k, Wrap ks (.all q b), cv⟩

/-! ## The invariant for first-only traces -/

theorem bad_of_lowPrefix {t : Ty} (h : ExactLookup.lowPrefix t = false) : Bad t := by
  induction t with
  | var => simp [ExactLookup.lowPrefix] at h
  | arr a b => simp [ExactLookup.lowPrefix] at h
  | abs k b => simp [ExactLookup.lowPrefix] at h
  | app f a => simp [ExactLookup.lowPrefix] at h
  | all k b ih =>
      by_cases hk : F1.firstKind k = true
      · letI : F1.FirstKind k := ⟨hk⟩
        have hb : ExactLookup.lowPrefix b = false := by
          simpa [ExactLookup.lowPrefix, hk] using h
        obtain ⟨ks, q, c, hks, hq, cv⟩ := ih hb
        refine ⟨k :: ks, q, c, ⟨inferInstance, hks⟩, hq, ?_⟩
        exact .all cv
      · exact ⟨[], k, b, trivial, (fun hf => hk hf.ok), .refl⟩

theorem bad_of_prefix {d : List Kind} {a : Ty} (ka : HasKind d a .star)
    (hbad : ExactLookup.prefixOK ka ≠ true) : Bad a := by
  let n := key ka
  have low : ExactLookup.lowPrefix n.val = false := by
    cases h : ExactLookup.lowPrefix n.val with
    | false => rfl
    | true => exact (hbad h).elim
  exact (bad_of_lowPrefix low).conv (Conv.sym n.property.2)

theorem bad_trace_aux {d : List Kind} {A : Ty} {g : List Ty} {m : Term}
    {t : Ty} {i : Nat} (tr : Trace d g m t) (subject : m = .var i)
    (slot : g[i]? = some A) (hA : Bad A)
    (ok : firstOnly tr = true) : Bad t := by
  induction tr generalizing i A with
  | var here hk =>
      cases subject
      obtain rfl := Option.some.inj (here.symm.trans slot)
      exact hA
  | lam => cases subject
  | app => cases subject
  | @gen q d m b g body ih =>
      have hs : m = .var i := subject
      have shifted : (g.map (Ty.rename Nat.succ))[i]? =
          some (A.rename Nat.succ) := by
        rw [List.getElem?_map]
        exact Option.map_eq_some_iff.mpr ⟨A, slot, rfl⟩
      exact bad_all q (ih hs shifted (bad_rename hA) ok)
  | @inst d g m q b a body ha ih =>
      have hs : m = .var i := subject
      have parts := Bool.and_eq_true_iff.mp ok
      letI : F1.FirstKind q := ⟨parts.2⟩
      exact bad_inst (q := q) inferInstance (ih hs slot hA parts.1)
  | conv body cv hk ih =>
      exact (ih subject slot hA ok).conv cv

theorem bad_trace {d : List Kind} {A : Ty} {g : List Ty} {t : Ty} {i : Nat}
    (tr : Trace d g (.var i) t) (slot : g[i]? = some A) (hA : Bad A)
    (ok : firstOnly tr = true) : Bad t :=
  bad_trace_aux tr rfl slot hA ok

theorem no_firstOnly_of_bad {d : List Kind} {A : Ty} {g : List Ty}
    {t : Ty} {i : Nat}
    (slot : g[i]? = some A) (hA : Bad A)
    (noUniversal : ∀ q b, ¬ Conv t (.all q b)) :
    ∀ tr : Trace d g (.var i) t, firstOnly tr = true → False := by
  intro tr ok
  obtain ⟨q, b, cv⟩ := bad_to_universal (bad_trace tr slot hA ok)
  exact noUniversal q b cv

/-! ## Combining the obstruction with the destructive witness -/

/-- A high normalized prefix gives one exact lookup that the fixed declaration
cannot replay with first-order term instantiations.

`PrefixWitness.expose` supplies a target with the same subject and context
which is not convertible to any universal, even if its proof uses arbitrary
conversion detours.  `bad_trace` says that every first-only proof from the
same declaration would make that target convertible to a universal. -/
theorem variable_prefix_obstruction {d : List Kind} {g : List Ty} {i : Nat}
    {A a : Ty} (source : HasType d g (.var i) a)
    (slot : g[i]? = some A) (ka : HasKind d A .star)
    (hbad : ExactLookup.prefixOK ka ≠ true) :
    ∃ t, HasType d g (.var i) t ∧
      (∀ q b, ¬ Conv t (.all q b)) ∧
      (∀ tr : Trace d g (.var i) t, firstOnly tr = true → False) := by
  obtain ⟨t, target, noUniversal⟩ := PrefixWitness.expose source
  refine ⟨t, target, noUniversal, ?_⟩
  exact no_firstOnly_of_bad slot (bad_of_prefix ka hbad) noUniversal

/-- Uniform exact replay from one fixed declaration is equivalent to the
normalized leading-prefix test.  The positive direction is the master replay
theorem; the negative direction uses one exposed target and the `Bad`
invariant above. -/
theorem uniform_iff {d : List Kind} {g : List Ty} {i : Nat}
    {A : Ty} (slot : g[i]? = some A) (ka : HasKind d A .star) :
    ExactLookup.prefixOK ka = true ↔
      ∀ t, HasType d g (.var i) t →
        ∃ tr : Trace d g (.var i) t, firstOnly tr = true := by
  constructor
  · intro ok t source
    exact ExactLookup.variable_prefix_replay source slot ka ok
  · intro all
    cases h : ExactLookup.prefixOK ka with
    | true => rfl
    | false =>
        have bad : ExactLookup.prefixOK ka ≠ true := by simp [h]
        have source : HasType d g (.var i) A := .var slot ka
        obtain ⟨t, target, noUniversal, noFirst⟩ :=
          variable_prefix_obstruction source slot ka bad
        obtain ⟨tr, good⟩ := all t target
        exact (noFirst tr good).elim

/-! ## A concrete fixed-declaration control -/

private abbrev U : Ty := Rigid.unitTy
private abbrev highDecl : Ty := .all Rigid.high (.arr U U)
private abbrev exposed : Ty := .arr U U

private theorem u_kind (d : List Kind) : HasKind d U .star :=
  .all (.arr (.var rfl) (.var rfl))

private theorem highDecl_kind : HasKind [] highDecl .star := by
  exact .all (.arr (u_kind _) (u_kind _))

private theorem high_argument : HasKind [] (.abs Rigid.unary exposed) Rigid.high := by
  exact .abs (.arr (u_kind _) (u_kind _))

private def exposedTrace : Trace [] [highDecl] (.var 0) exposed := by
  have source : Trace [] [highDecl] (.var 0) highDecl :=
    .var rfl highDecl_kind
  exact .inst source high_argument

private theorem exposed_not_all : ∀ q b, ¬ Conv exposed (.all q b) := by
  intro q b cv
  exact NormalInversion.arrow_not_all cv

theorem high_prefix_obstruction :
    HasType [] [highDecl] (.var 0) exposed ∧
      ¬ ∃ tr : Trace [] [highDecl] (.var 0) exposed, firstOnly tr = true := by
  refine ⟨exposedTrace.typing, ?_⟩
  intro h
  obtain ⟨tr, ok⟩ := h
  have bad : Bad highDecl := by
    have hq : ¬ F1.FirstKind Rigid.high := by
      intro hf
      exact F1.not_firstKind_order_two
        (by simpa [Rigid.high, Rigid.unary] using hf)
    exact ⟨[], Rigid.high, (.arr U U), trivial, hq, .refl⟩
  exact no_firstOnly_of_bad rfl bad exposed_not_all tr ok

/-! The same invariant crosses an ordinary outer binder before the high one. -/

private abbrev lowHighDecl : Ty := .all .star highDecl

private theorem lowHighDecl_kind : HasKind [] lowHighDecl .star := by
  exact .all (.all (.arr (u_kind _) (u_kind _)))

theorem low_then_high_prefix_obstruction :
    ∃ t, HasType [] [lowHighDecl] (.var 0) t ∧
      (∀ q b, ¬ Conv t (.all q b)) ∧
      (∀ tr : Trace [] [lowHighDecl] (.var 0) t,
        firstOnly tr = true → False) := by
  have source : HasType [] [lowHighDecl] (.var 0) lowHighDecl :=
    .var rfl lowHighDecl_kind
  obtain ⟨t, target, noUniversal⟩ := PrefixWitness.expose source
  refine ⟨t, target, noUniversal, ?_⟩
  have bad : Bad lowHighDecl := by
    apply bad_of_lowPrefix
    simp [ExactLookup.lowPrefix, F1.firstKind]
  exact no_firstOnly_of_bad rfl bad noUniversal

end FrontierResearch.Lowering.PrefixObstruction
