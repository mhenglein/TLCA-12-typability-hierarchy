import FrontierResearch.Lowering.MonomorphicObserver
import FrontierResearch.Lowering.TraceLowering

/-! Exact ordinary arrow outputs of an unrestricted observer at I = λX.X
and D = λX.X→X. The free constructor variables in the observer are proper. -/
namespace FrontierResearch.Lowering.ObserverPairs

open Problem5 Problem5.Omega ConversionCore ConversionNormal MonomorphicObservation

/-- Ordinary arrow trees, with any proper free variable at a leaf. -/
inductive Ordinary : Ty → Prop where
  | var : Ordinary (.var i)
  | arr : Ordinary a → Ordinary b → Ordinary (.arr a b)

/-- Pair the same variable; take arrows componentwise; or apply the unary
input, which leaves the first output alone and doubles the second. -/
inductive Generated : Ty → Ty → Prop where
  | var : Generated (.var i) (.var i)
  | arr : Generated a b → Generated c d → Generated (.arr a c) (.arr b d)
  | dup : Generated a b → Generated a (.arr b b)

private theorem normal (h : Ordinary a) : BetaNormal a := by
  induction h with
  | var => exact .var
  | arr _ _ l r => exact .arr l r

private theorem same_normal (ha : BetaNormal a) (hb : BetaNormal b) (eq : Conv a b) : a = b := by
  obtain ⟨_, l, r⟩ := convJoin eq
  exact (normalStarEq ha l).symm.trans (normalStarEq hb r)

private theorem arrow_parts (ht : Ordinary t) (eq : Conv (.arr a b) t) :
    ∃ x y, t = .arr x y ∧ Ordinary x ∧ Ordinary y ∧ Conv a x ∧ Conv b y := by
  obtain ⟨_, l, r⟩ := convJoin eq
  obtain rfl := normalStarEq (normal ht) r
  obtain ⟨x, y, root, left, right⟩ := TraceLowering.star_arrow l
  cases root
  cases ht with
  | arr p q => exact ⟨x, y, rfl, p, q, starToConv left, starToConv right⟩

private theorem all_disjoint (ht : Ordinary t) (eq : Conv (.all k b) t) : False := by
  obtain ⟨_, l, r⟩ := convJoin eq
  obtain rfl := normalStarEq (normal ht) r
  obtain ⟨_, root, _⟩ := TraceLowering.star_all l
  cases ht <;> cases root

/-- At proper kind only the ordinary observations are tested. This allows
higher universals anywhere inside an observer, including in discarded inputs. -/
private def Rel : Kind → Ty → Ty → Prop
  | .star, a, b => ∀ {x y}, Ordinary x → Ordinary y → Conv a x → Conv b y → Generated x y
  | .arr k l, f, g => ∀ {a b}, Rel k a b → Rel l (.app f a) (.app g b)

private theorem rel_conv (k : Kind) {a b a' b'} (h : Rel k a b) (ca : Conv a' a) (cb : Conv b' b) :
    Rel k a' b' := by
  induction k generalizing a b a' b' with
  | star => exact fun ox oy lx ry => h ox oy (ca.sym.trans lx) (cb.sym.trans ry)
  | arr k l _ ih =>
    intro x y xy
    exact ih (h xy) (.app ca .refl) (.app cb .refl)

private theorem rel_var (i : Nat) : Rel .star (.var i) (.var i) := by
  intro x y ox oy a b
  obtain rfl := same_normal .var (normal ox) a
  obtain rfl := same_normal .var (normal oy) b
  exact .var

private theorem rel_arrow (left : Rel .star a b) (right : Rel .star c e) :
    Rel .star (.arr a c) (.arr b e) := by
  intro x y ox oy l r
  obtain ⟨_, _, rfl, ox₁, ox₂, cx₁, cx₂⟩ := arrow_parts ox l
  obtain ⟨_, _, rfl, oy₁, oy₂, cy₁, cy₂⟩ := arrow_parts oy r
  exact .arr (left ox₁ oy₁ cx₁ cy₁) (right ox₂ oy₂ cx₂ cy₂)

private theorem inputs_related : Rel Finite.unaryKind identityConstructor doubleArrowConstructor := by
  intro a b h
  refine rel_conv .star (a := a) (b := Ty.arr b b) (a' := .app identityConstructor a)
    (b' := .app doubleArrowConstructor b) ?_ Conv.beta Conv.beta
  intro x y ox oy l r
  obtain ⟨v, w, rfl, ov, ow, cv, cw⟩ := arrow_parts oy r
  obtain rfl := same_normal (normal ov) (normal ow) (cv.sym.trans cw)
  exact .dup (h ox ov l cv)

private abbrev RelEnv (d : List Kind) (s t : Nat → Ty) :=
  ∀ {i k}, d[i]? = some k → Rel k (s i) (t i)

private theorem beta_sub (b : Ty) (s : Nat → Ty) (x : Ty) :
    Conv (.app (.abs k (b.subst (liftSub s))) x) (b.subst (pushSub s id x)) := by
  rw [← instantiateAbsSub]
  have h : upRen id = id := by funext i; cases i <;> rfl
  rw [h, renameId]
  exact .beta

private theorem fundamental (h : HasKind d m k) {s t : Nat → Ty} (env : RelEnv d s t) :
    Rel k (m.subst s) (m.subst t) := by
  induction h generalizing s t with
  | var look => exact env look
  | arr _ _ l r => exact rel_arrow (l env) (r env)
  | all => exact fun ox _ cv _ => False.elim (all_disjoint ox cv)
  | @abs q d b k _ ih =>
    intro x y related
    have ext : RelEnv (q :: d) (pushSub s id x) (pushSub t id y) := by
      intro i j entry
      cases i with
      | zero =>
        cases Option.some.inj entry
        exact related
      | succ i => simpa [pushSub, renameId] using env (i := i) entry
    exact rel_conv k (ih ext) (beta_sub b s x) (beta_sub b t y)
  | app _ _ f u => exact (f env) (u env)

private theorem realize_body (h : Generated a b) (ha : HasKind d a .star) :
    ∃ t, HasKind (Finite.unaryKind :: d) t .star ∧
      Conv (instantiate t identityConstructor) a ∧ Conv (instantiate t doubleArrowConstructor) b := by
  induction h with
  | @var i =>
    cases ha with
    | var look => exact ⟨.var (i+1), .var (i := i+1) look, .refl, .refl⟩
  | arr _ _ il ir =>
    cases ha with
    | arr hl hr =>
      obtain ⟨l, lk, la, lb⟩ := il hl
      obtain ⟨r, rk, ra, rb⟩ := ir hr
      exact ⟨.arr l r, .arr lk rk, .arr la ra, .arr lb rb⟩
  | dup _ ih =>
    obtain ⟨t, tk, ca, cb⟩ := ih ha
    refine ⟨.app (.var 0) t, .app (.var rfl) tk, ?_, ?_⟩
    · exact Conv.beta.trans ca
    · exact Conv.beta.trans (.arr cb cb)

/-- Exact for ordinary outputs in any context of proper free variables.
The observer can use the full constructor language internally. -/
theorem realizable_iff (hd : UnaryProbe.ProperOnly d) (ha : HasKind d a .star)
    (oa : Ordinary a) (ob : Ordinary b) :
    (∃ h, HasKind d h Finite.highKind ∧ Conv (.app h identityConstructor) a ∧
      Conv (.app h doubleArrowConstructor) b) ↔ Generated a b := by
  constructor
  · rintro ⟨h, hk, ci, cd⟩
    have env : RelEnv d Ty.var Ty.var := by
      intro i k look
      cases hd look
      exact rel_var i
    have paired := @fundamental _ _ _ hk Ty.var Ty.var env identityConstructor
      doubleArrowConstructor (@inputs_related) a b oa ob
    rw [tyIdentity] at paired
    exact paired ci cd
  · intro pair
    obtain ⟨t, k, ci, cd⟩ := realize_body pair ha
    exact ⟨.abs Finite.unaryKind t, .abs k, Conv.beta.trans ci, Conv.beta.trans cd⟩

/-- Both ways of making a right-hand arrow remain possible. Each recursive
call removes its outer arrow, so membership is decidable. -/
def accepts (a : Ty) : Ty → Bool
  | .var j => decide (a = .var j)
  | .arr b d =>
    (decide (b = d) && accepts a b) || match a with
      | .arr x y => accepts x b && accepts y d
      | _ => false
  | _ => false

private theorem accepts_sound (a b : Ty) (h : accepts a b = true) : Generated a b := by
  induction b generalizing a with
  | var i =>
    have same : a = .var i := by simpa [accepts] using h
    exact same ▸ Generated.var
  | arr b d ib id =>
    simp only [accepts, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨rfl, hb⟩ | h
    · exact .dup (ib _ hb)
    · cases a with
      | arr x y =>
        obtain ⟨left, right⟩ := Bool.and_eq_true_iff.mp h
        exact .arr (ib _ left) (id _ right)
      | var | abs | all | app => contradiction
  | all | abs | app => contradiction

/-- The test accepts exactly the generated pairs. -/
theorem accepts_iff : accepts a b = true ↔ Generated a b := by
  constructor
  · exact accepts_sound _ _
  · intro p
    induction p with
    | var => simp [accepts]
    | arr _ _ il ir => simp [accepts, il, ir]
    | dup _ ih => simp [accepts, ih]

/-- Executable decision from ordinary outputs alone. -/
theorem accepts_iff_observer (hd : UnaryProbe.ProperOnly d) (ha : HasKind d a .star)
    (oa : Ordinary a) (ob : Ordinary b) :
    accepts a b = true ↔ ∃ h, HasKind d h Finite.highKind ∧
      Conv (.app h identityConstructor) a ∧ Conv (.app h doubleArrowConstructor) b :=
  accepts_iff.trans (realizable_iff hd ha oa ob).symm

/-- Both demands keep the same leftmost and rightmost variable, so either
arrow erasure from C042 agrees. Duplication on just one side of the middle
arrow is possible, but an unbalanced duplication of a lone variable is not. -/
theorem controls (i : Nat) :
    let x := Ty.var i
    let xx := Ty.arr x x
    accepts xx (.arr xx x) = true ∧
    accepts x (.arr xx x) = false := by
  simp [accepts]

end FrontierResearch.Lowering.ObserverPairs
