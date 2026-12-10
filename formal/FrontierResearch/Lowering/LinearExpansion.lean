import FrontierResearch.Lowering.NormalProducer
import FrontierResearch.Lowering.Subject
import FrontierResearch.Lowering.FixedOperator
import FrontierResearch.Lowering.Splice

/-! Reintroducing a linearly used beta argument into a simply typed derivation.

The public statements below use `Simple` rather than arbitrary F₁ proofs.  The
distinguished context insertion is explicit so that the same lemmas can be
used below lambdas and by independent path builders. -/
namespace FrontierResearch.Lowering.LinearExpansion

open Problem5 Problem5.Omega
open Subject SingleRedex FixedOperator NormalProducer ObserverPairs
open Splice ObserverVariable

def eraseRen : Nat → Nat → Nat
  | 0, 0 => 0
  | 0, i + 1 => i
  | _ + 1, 0 => 0
  | k + 1, i + 1 => eraseRen k i + 1

def eraseSub (k : Nat) (v : Term) (i : Nat) : Term :=
  if i = k then v else .var (eraseRen k i)

def insertAt : Nat → Ty → List Ty → List Ty
  | 0, a, g => a :: g
  | _ + 1, _, [] => []
  | k + 1, a, x :: g => x :: insertAt k a g

private theorem eraseRen_succ (k i : Nat) :
    eraseRen (k + 1) (i + 1) = eraseRen k i + 1 := by
  rfl

private theorem eraseRen_up (k i : Nat) :
    upRen (eraseRen k) i = eraseRen (k + 1) i := by
  cases i with
  | zero => rfl
  | succ i => rfl

private theorem eraseRen_up_fun (k : Nat) :
    upRen (eraseRen k) = eraseRen (k + 1) := by
  funext i
  exact eraseRen_up k i

private theorem eraseRen_lt (k i : Nat) (h : i < k) : eraseRen k i = i := by
  induction k generalizing i with
  | zero => omega
  | succ k ih =>
    cases i with
    | zero => rfl
    | succ i =>
      rw [eraseRen_succ]
      have : i < k := by omega
      rw [ih i this]

private theorem eraseRen_gt (k i : Nat) (h : k < i) : eraseRen k i = i - 1 := by
  induction k generalizing i with
  | zero => cases i with | zero => omega | succ i => rfl
  | succ k ih =>
    cases i with
    | zero => omega
    | succ i =>
      rw [eraseRen_succ]
      by_cases small : k < i
      · rw [ih i small]
        omega
      · omega

theorem eraseSub_zero (v : Term) : eraseSub 0 v = Subject.one v := by
  funext i
  cases i <;> rfl

theorem eraseSub_lift (k : Nat) (v : Term) :
    Subject.lift (eraseSub k v) = eraseSub (k + 1) (Subject.rename Nat.succ v) := by
  funext i
  cases i with
  | zero => rfl
  | succ i =>
    by_cases eq : i = k
    · subst i
      simp [Subject.lift, eraseSub]
    · simp [Subject.lift, Subject.rename, eraseSub, eraseRen_succ, eq]

private theorem outside_eraseSub (k : Nat) (v : Term) :
    (∀ i, i < k → eraseSub k v i = .var i) ∧
      (∀ i, k < i → eraseSub k v i = .var (i - 1)) := by
  constructor
  · intro i hi
    simp [eraseSub, eraseRen_lt k i hi, Nat.ne_of_lt hi]
  · intro i hi
    simp [eraseSub, eraseRen_gt k i hi, Nat.ne_of_gt hi]

private theorem outside_lift {k : Nat} {s : Nat → Term}
    (outside : (∀ i, i < k → s i = .var i) ∧
      (∀ i, k < i → s i = .var (i - 1))) :
    (∀ i, i < k + 1 → Subject.lift s i = .var i) ∧
      (∀ i, k + 1 < i → Subject.lift s i = .var (i - 1)) := by
  constructor
  · intro i hi
    cases i with
    | zero => rfl
    | succ i =>
      simp only [Subject.lift]
      rw [outside.1 i (by omega)]
      rfl
  · intro i hi
    cases i with
    | zero => omega
    | succ i =>
      simp only [Subject.lift]
      rw [outside.2 i (by omega)]
      simp [Subject.rename]
      omega

private theorem subst_erase (m : Term) (k : Nat) (s : Nat → Term)
    (outside : (∀ i, i < k → s i = .var i) ∧
      (∀ i, k < i → s i = .var (i - 1)))
    (no : occurrences k m = 0) :
    Subject.subst s m = Subject.rename (eraseRen k) m := by
  induction m generalizing k s with
  | var i =>
    by_cases eq : i = k
    · subst i
      simp [occurrences] at no
    · by_cases lt : i < k
      · simp [Subject.subst, Subject.rename, outside.1 i lt,
          eraseRen_lt k i lt]
      · have gt : k < i := by omega
        simp [Subject.subst, Subject.rename, outside.2 i gt,
          eraseRen_gt k i gt]
  | lam b ih =>
    simp only [Subject.subst, Subject.rename]
    apply congrArg Term.lam
    rw [eraseRen_up_fun]
    apply ih (k := k + 1) (s := Subject.lift s)
    · exact outside_lift outside
    · simpa [occurrences] using no
  | app f u ihf ihu =>
    simp only [Subject.subst, Subject.rename, occurrences] at no ⊢
    have nof : occurrences k f = 0 := by omega
    have nou : occurrences k u = 0 := by omega
    rw [ihf (k := k) (s := s) outside nof,
      ihu (k := k) (s := s) outside nou]

theorem subst_unused (b w : Term) (k : Nat) (no : occurrences k b = 0) :
    Subject.subst (eraseSub k w) b = Subject.rename (eraseRen k) b :=
  subst_erase b k _ (outside_eraseSub k w) no

theorem insert_lookup {k : Nat} {a : Ty} {g : List Ty} {i : Nat}
    (look : g[eraseRen k i]? = some t) (neq : i ≠ k) :
    (insertAt k a g)[i]? = some t := by
  induction k generalizing g i with
  | zero =>
    cases i with
    | zero => exact (neq rfl).elim
    | succ i => simpa [insertAt, eraseRen] using look
  | succ k ih =>
    cases g with
    | nil => simp at look
    | cons x g =>
      cases i with
      | zero => simpa [insertAt, eraseRen] using look
      | succ i =>
        simp only [insertAt, eraseRen] at look ⊢
        apply ih (g := g) (i := i)
        · simpa using look
        · intro bad
          apply neq
          simp [bad]

theorem insert_self {k : Nat} {a : Ty} {g : List Ty}
    (bound : k ≤ g.length) : (insertAt k a g)[k]? = some a := by
  induction k generalizing g with
  | zero => rfl
  | succ k ih =>
    cases g with
    | nil => simp at bound
    | cons x g =>
      simp only [insertAt]
      exact ih (by simp at bound; omega)

private theorem simple_insert {m : Term} (h : Simple d g
    (Subject.rename (eraseRen k) m) t) (no : occurrences k m = 0)
    (bound : k ≤ g.length) (a : Ty) :
    Simple d (insertAt k a g) m t := by
  induction m generalizing k g t with
  | var i =>
    cases h with
    | var look ot hk =>
      have neq : i ≠ k := by
        intro eq
        subst i
        simp [occurrences] at no
      exact .var (insert_lookup look neq) ot hk
  | lam b ih =>
    cases h with
    | lam ot hk hb =>
      apply Simple.lam ot hk
      apply ih (k := k + 1) (g := _ :: g) (t := _)
      · simpa [eraseRen_up_fun] using hb
      · simpa [occurrences] using no
      · change k + 1 ≤ (_ :: g).length
        simp only [List.length_cons]
        omega
  | app f u ihf ihu =>
    cases h with
    | app hf hu =>
      have nof : occurrences k f = 0 := by
        simp only [occurrences] at no
        omega
      have nou : occurrences k u = 0 := by
        simp only [occurrences] at no
        omega
      exact .app (ihf (k := k) (g := g) (t := _) hf nof bound)
        (ihu (k := k) (g := g) (t := _) hu nou bound)

theorem simple_unrename (m : Term) {r : Nat → Nat} {g ctx : List Ty}
    (same : ∀ i, ctx[i]? = g[r i]?)
    (h : Simple d g (Subject.rename r m) t) : Simple d ctx m t := by
  induction m generalizing r g ctx t with
  | var i =>
    cases h with
    | var look ot hk => exact .var ((same i).trans look) ot hk
  | app f u ihf ihu =>
    cases h with
    | app hf hu => exact .app (ihf same hf) (ihu same hu)
  | lam b ih =>
    cases h with
    | lam ot hk hb =>
      apply Simple.lam ot hk
      apply ih (r := upRen r) (g := _ :: g) (ctx := _ :: ctx)
      · intro i
        cases i with
        | zero => rfl
        | succ i => simpa [upRen] using same i
      · exact hb

private theorem expand_at {b w : Term} (k : Nat)
    (one : occurrences k b = 1) (bound : k ≤ g.length)
    (h : Simple d g (Subject.subst (eraseSub k w) b) t) :
    ∃ a, Simple d (insertAt k a g) b t ∧ Simple d g w a := by
  induction b generalizing k g t w with
  | var i =>
    have eq : i = k := by
      by_cases neq : i = k
      · exact neq
      · simp [occurrences, Ne.symm neq] at one
    subst i
    have hw : Simple d g w t := by
      simpa [Subject.subst, eraseSub] using h
    have ot := hw.result_ordinary
    have kt := F1.Boundary.typing_is_proper hw.first
    exact ⟨t, .var (insert_self bound) ot kt, hw⟩
  | lam b ih =>
    cases h with
    | @lam q ctx body result ot hk hb =>
      have body_one : occurrences (k + 1) b = 1 := by
        simpa [occurrences] using one
      have body_bound : k + 1 ≤ (q :: g).length := by
        simp only [List.length_cons]
        omega
      have body_h : Simple d (q :: g)
          (Subject.subst (eraseSub (k + 1) (Subject.rename Nat.succ w)) b) result := by
        simpa [eraseSub_lift] using hb
      obtain ⟨a, body, arg⟩ := ih (k := k + 1) (g := q :: g)
        (t := result) (w := Subject.rename Nat.succ w)
        body_one body_bound body_h
      have arg' : Simple d g w a := by
        apply simple_unrename w (r := Nat.succ) (g := q :: g) (ctx := g)
          (fun i => by simp)
        exact arg
      exact ⟨a, .lam ot hk body, arg'⟩
  | app f u ihf ihu =>
    cases h with
    | app hf hu =>
      have split :
          (occurrences k f = 1 ∧ occurrences k u = 0) ∨
          (occurrences k f = 0 ∧ occurrences k u = 1) := by
        simp only [occurrences] at one
        omega
      rcases split with ⟨f_one, u_zero⟩ | ⟨f_zero, u_one⟩
      · obtain ⟨a, f_body, arg⟩ := ihf (k := k) (g := g) (t := _)
          (w := w) f_one bound hf
        have hu' := hu
        rw [subst_erase u k (eraseSub k w) (outside_eraseSub k w) u_zero] at hu'
        have u_body := simple_insert hu' u_zero bound a
        exact ⟨a, .app f_body u_body, arg⟩
      · obtain ⟨a, u_body, arg⟩ := ihu (k := k) (g := g) (t := _)
          (w := w) u_one bound hu
        have hf' := hf
        rw [subst_erase f k (eraseSub k w) (outside_eraseSub k w) f_zero] at hf'
        have f_body := simple_insert hf' f_zero bound a
        exact ⟨a, .app f_body u_body, arg⟩

/-- Reverse one beta step when its bound variable is used exactly once. -/
theorem linear_beta {b v : Term} (once : occurrences 0 b = 1)
    (h : Simple d g (Subject.inst b v) t) :
    Simple d g (.app (.lam b) v) t := by
  have expanded : Simple d g
      (Subject.subst (eraseSub 0 v) b) t := by
    simpa [Subject.inst, eraseSub_zero] using h
  obtain ⟨a, body, arg⟩ := expand_at (b := b) (w := v) 0 once
    (Nat.zero_le _) expanded
  have oa := arg.result_ordinary
  have ka := F1.Boundary.typing_is_proper arg.first
  exact .app (.lam oa ka body) arg

/-- The contextual reduction relation whose beta constructor is restricted to
   a single use of the bound variable. -/
inductive LinearStep : Term → Term → Prop where
  | beta (b v : Term) (once : occurrences 0 b = 1) :
      LinearStep (.app (.lam b) v) (Subject.inst b v)
  | lam : LinearStep m n → LinearStep (.lam m) (.lam n)
  | left : LinearStep f g → LinearStep (.app f u) (.app g u)
  | right : LinearStep u v → LinearStep (.app f u) (.app f v)

inductive LinearSteps : Term → Term → Prop where
  | refl (m : Term) : LinearSteps m m
  | cons : LinearStep m n → LinearSteps n u → LinearSteps m u

theorem subject_step_of_linear {m n : Term} :
    LinearStep m n → Subject.Step m n
  | .beta b v _ => .beta b v
  | .lam h => .lam (subject_step_of_linear h)
  | .left h => .left (subject_step_of_linear h)
  | .right h => .right (subject_step_of_linear h)

theorem subject_steps_of_linear {m n : Term} :
    LinearSteps m n → Subject.Steps m n
  | .refl m => .refl m
  | .cons h hs => .cons (subject_step_of_linear h) (subject_steps_of_linear hs)

theorem simple_linear_step (h : Simple d g n t) (step : LinearStep m n) :
    Simple d g m t := by
  induction step generalizing g t with
  | beta b v once => exact linear_beta once h
  | lam inner ih =>
    cases h with
    | lam ot hk hb => exact .lam ot hk (ih hb)
  | left inner ih =>
    cases h with
    | app hf hu => exact .app (ih hf) hu
  | right inner ih =>
    cases h with
    | app hf hu => exact .app hf (ih hu)

theorem simple_linear_steps (h : Simple d g n t) (steps : LinearSteps m n) :
    Simple d g m t := by
  induction steps with
  | refl => exact h
  | cons step rest ih => exact simple_linear_step (ih h) step

/-- A witnessed finite linear path preserves an exact atomic simple judgment. -/
theorem simple_atomic_path (path : LinearSteps m (.var i))
    (h : Simple d g (.var i) a) : Simple d g m a :=
  simple_linear_steps h path

private abbrev demoBody : Term :=
  .lam (.app (.var 1) (.var 0))

theorem controls :
    Simple D G (Subject.inst demoBody Term.identity) (.arr Y Y) ∧
      Simple D G (.app (.lam demoBody) Term.identity) (.arr Y Y) := by
  have yOrd : Ordinary Y := .var
  have yKind : F1.HasKind D Y .star := .var rfl
  have inner : Simple D (Y :: Y :: G) (.var 0) Y :=
    .var rfl yOrd yKind
  have idAt : Simple D (Y :: G) (.lam (.var 0)) (.arr Y Y) :=
    .lam yOrd yKind inner
  have appAt : Simple D (Y :: G)
      (.app (.lam (.var 0)) (.var 0)) Y :=
    .app idAt (.var rfl yOrd yKind)
  have instantiated' : Simple D G
      (Subject.inst demoBody Term.identity) (.arr Y Y) := by
    simpa [demoBody, Term.identity, Subject.inst, Subject.subst, Subject.one,
      Subject.lift, Subject.rename, upRen] using (Simple.lam yOrd yKind appAt)
  exact ⟨instantiated', linear_beta (by decide) instantiated'⟩

private abbrev doubleBody : Term :=
  .app (.var 0) (.var 0)

/-- A duplicated occurrence is intentionally outside the linear fragment. -/
theorem double_control : ¬ occurrences 0 doubleBody = 1 := by
  decide

theorem path_control :
    LinearSteps (.app (.lam demoBody) Term.identity)
      (Subject.inst demoBody Term.identity) := by
  exact .cons (.beta demoBody Term.identity (by decide)) (.refl _)

/-- The preceding concrete path transports the exact result backwards. -/
theorem path_typing_control :
    Simple D G (.app (.lam demoBody) Term.identity) (.arr Y Y) := by
  exact simple_linear_steps controls.1 path_control

/-- An explicit finite path ending at a variable preserves its exact type. -/
theorem atomic_control :
    Simple D G (.app (.lam (.var 0)) (.var 0)) Y := by
  have yOrd : Ordinary Y := .var
  have yKind : F1.HasKind D Y .star := .var rfl
  have endpoint : Simple D G (.var 0) Y :=
    .var rfl yOrd yKind
  have path : LinearSteps (.app (.lam (.var 0)) (.var 0)) (.var 0) := by
    exact .cons (.beta (.var 0) (.var 0) (by decide)) (.refl _)
  exact simple_atomic_path path endpoint

end FrontierResearch.Lowering.LinearExpansion
