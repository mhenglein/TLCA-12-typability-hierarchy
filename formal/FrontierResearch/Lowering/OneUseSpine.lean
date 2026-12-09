import FrontierResearch.Lowering.FixedOperator
import FrontierResearch.Lowering.NormalSpine

/-! The head of a normal operator at W → W, and the number of arguments
that a single use of its polymorphic input can take. -/
namespace FrontierResearch.Lowering.OneUseSpine

open Problem5 Problem5.Omega FixedOperator SingleRedex ObserverVariable NormalSpine
open ObserverPairs (Ordinary)

private theorem normal_head (m : Term) (normal : redexes m = 0)
    (notLam : ∀ b, m ≠ .lam b) : ∃ i, Headed i m := by
  induction m with
  | var i => exact ⟨i, .var⟩
  | lam b => exact (notLam b rfl).elim
  | app f u ih _ =>
    simp only [redexes] at normal
    obtain ⟨i, prev⟩ := ih (by omega) (by
      rintro b rfl
      change 1 + redexes (.lam b) + redexes u = 0 at normal
      omega)
    exact ⟨i, .app prev⟩

private theorem head_width (h : Headed i m) : i + 1 ≤ freeWidth m := by
  induction h with
  | var => exact Nat.le_refl _
  | @app f _ _ ih => exact Nat.le_trans ih (Nat.le_max_left _ _)

private theorem w_kind (d : List Kind) : HasKind d W .star :=
  .all (.all (.arr (.var rfl) (.arr (.var rfl) (.var rfl))))

private abbrev D := [Kind.star, Kind.star]
private abbrev X := Ty.var 1
private abbrev Y := Ty.var 0

private theorem open_W (h : HasType [] [t] b W) :
    HasType D [t] b (.arr X (.arr Y X)) := by
  have lift := PointwiseSource.substitute_types (e := D) (s := Ty.var) h (fun {_ _} look => by simp at look)
  have lifted : HasType D [t] b W := by simpa [ConversionCore.tyIdentity] using lift
  exact .inst (.inst lifted (HasKind.var (i := 1) rfl)) (HasKind.var (i := 0) rfl)

/-- Count only arguments to the head variable. Each right branch is one
argument, whatever its own internal applications. -/
def headArity : Term → Nat
  | .app f _ => headArity f + 1
  | _ => 0

/-- The polymorphic argument is at the head, under zero, one or two
further lambdas. The indices account for those lambdas. -/
inductive OuterHead : Term → Prop where
  | zero : Headed 0 m → OuterHead m
  | one : Headed 1 m → OuterHead (.lam m)
  | two : Headed 2 m → OuterHead (.lam (.lam m))

private theorem after_two (h : HasType D [y,x,r] m X) (cy : Conv y Y) (cx : Conv x X)
    (hn : redexes m = 0) (used : occurrences 2 m ≠ 0) : Headed 2 m := by
  have neutral : ∀ b, m ≠ .lam b := by
    rintro b rfl
    obtain ⟨_,_,_,_,bad,_⟩ := NormalInversion.ordinary_lambda h Ordinary.var
    cases bad
  obtain ⟨i,head⟩ := normal_head _ hn neutral
  have bound := Nat.le_trans (head_width head) (source_scope h)
  change i + 1 ≤ 3 at bound
  match i with
  | 0 =>
    obtain ⟨_, relate⟩ := atomic_head h head rfl cy
    have impossible : Y = X := relate.exact_type Ordinary.var Ordinary.var
    cases impossible
  | 1 =>
    obtain ⟨rfl,_⟩ := atomic_head h head rfl cx
    exact (used rfl).elim
  | 2 => exact head
  | i+3 => omega

private theorem after_one (h : HasType D [x,r] m (.arr Y X)) (cx : Conv x X)
    (hn : redexes m = 0) (used : occurrences 1 m ≠ 0) : OuterHead (.lam m) := by
  by_cases isLam : ∃ b, m = .lam b
  · obtain ⟨b,rfl⟩ := isLam
    obtain ⟨_,_,y,_,eq,_,_,body,cy,endTy⟩ :=
      NormalInversion.ordinary_lambda h (Ordinary.arr .var .var)
    cases eq
    exact .two (after_two (.conv body endTy (.var rfl)) cy cx hn used)
  · obtain ⟨i,head⟩ := normal_head _ hn (fun b eq => isLam ⟨b,eq⟩)
    have bound := Nat.le_trans (head_width head) (source_scope h)
    change i + 1 ≤ 2 at bound
    match i with
    | 0 =>
      obtain ⟨_, relate⟩ := atomic_head h head rfl cx
      have bad := relate.exact_type Ordinary.var (Ordinary.arr .var .var)
      cases bad
    | 1 => exact .one head
    | i+2 => omega

/-- For any normal operator at W → W whose outer binder occurs, the
head is that binder. No bound on the number of its occurrences is assumed. -/
theorem outer_head (typed : HasType [] [] (.lam b) (.arr W W)) (hn : redexes b = 0)
    (used : occurrences 0 b ≠ 0) : OuterHead b := by
  obtain ⟨r,_,body,_,result⟩ := NormalInversion.arrow_lambda typed
  have atW := HasType.conv body result (w_kind [])
  by_cases isLam : ∃ m, b = .lam m
  · obtain ⟨m,rfl⟩ := isLam
    obtain ⟨_,_,x,_,eq,_,_,inner,cx,rest⟩ :=
      NormalInversion.ordinary_lambda (open_W atW) (Ordinary.arr .var (.arr .var .var))
    cases eq
    exact after_one (.conv inner rest (.arr (.var rfl) (.var rfl))) cx hn used
  · obtain ⟨i,head⟩ := normal_head _ hn (fun b eq => isLam ⟨b,eq⟩)
    have bound := Nat.le_trans (head_width head) (source_scope atW)
    change i + 1 ≤ 1 at bound
    have : i = 0 := by omega
    exact .zero (this ▸ head)

/-- When the head occurs once, each term argument contains zero free
occurrences of that head, including occurrences below its own lambdas. -/
inductive CleanArgs (i : Nat) : Term → Prop where
  | var : CleanArgs i (.var i)
  | app : CleanArgs i f → occurrences i u = 0 → CleanArgs i (.app f u)

private theorem occurrences_pos (head : Headed i m) : 0 < occurrences i m := by
  induction head with
  | var => simp [occurrences]
  | app _ ih => simp only [occurrences]; omega

theorem clean_args (head : Headed i m) (once : occurrences i m = 1) : CleanArgs i m := by
  induction head with
  | var => exact .var
  | app prev ih =>
    have pos := occurrences_pos prev
    simp only [occurrences] at once
    exact .app (ih (by omega)) (by omega)

theorem one_use_shape (typed : HasType [] [] (.lam b) (.arr W W)) (hn : redexes b = 0)
    (once : occurrences 0 b = 1) : CleanArgs 0 b ∨
    (∃ m, b = .lam m ∧ CleanArgs 1 m) ∨ (∃ m, b = .lam (.lam m) ∧ CleanArgs 2 m) := by
  cases outer_head typed hn (by omega) with
  | zero h => exact .inl (clean_args h once)
  | one h => exact .inr (.inl ⟨_,rfl,clean_args h once⟩)
  | two h => exact .inr (.inr ⟨_,rfl,clean_args h once⟩)


open PointwiseSelfApplication (U)
open NonErasingControl (uses nonErasing)

/-- With I = λz.z, start at r I y and append n copies of I. The
surrounding body then supplies x. The head r is never duplicated. -/
def chain : Nat → Term
  | 0 => .app (.app (.var 2) Term.identity) (.var 0)
  | n+1 => .app (chain n) Term.identity

def longOperator (n : Nat) : Term := .lam (.lam (.lam (.app (chain n) (.var 1))))

private theorem chain_head (n : Nat) : Headed 2 (chain n) := by
  induction n with
  | zero => exact .app (.app .var)
  | succ _ ih => exact .app ih

private theorem app_redexes (head : Headed i f) (u : Term) :
    redexes (.app f u) = redexes f + redexes u := by
  cases head <;> change 0 + _ + _ = _ + _ <;> omega

private theorem chain_shape (n : Nat) :
    headArity (chain n) = n + 2 ∧ freeWidth (chain n) = 3 ∧
    redexes (chain n) = 0 ∧ nonErasing (chain n) = true ∧
    uses 0 (chain n) = true ∧ uses 2 (chain n) = true ∧ occurrences 2 (chain n) = 1 := by
  induction n with
  | zero => decide
  | succ n ih =>
    obtain ⟨a,b,c,d,e,f,g⟩ := ih
    simp [chain, headArity, a, freeWidth, b, app_redexes (chain_head n), c,
      nonErasing, d, uses, e, f, occurrences, g, Term.identity, redexes]

private theorem u_kind (d : List Kind) : F1.HasKind d U .star := .all (.arr (.var rfl) (.var rfl))

private theorem identity_u (d : List Kind) (g : List Ty) : F1.HasType d g Term.identity U :=
  .gen (.lam (.var rfl) (.var rfl (.var rfl)))

private theorem w_first (d : List Kind) : F1.HasKind d W .star :=
  .all (.all (.arr (.var rfl) (.arr (.var rfl) (.var rfl))))

private theorem chain_first (n : Nat) : F1.HasType D [Y,X,W] (chain n) U := by
  induction n with
  | zero =>
    have r : F1.HasType D [Y,X,W] (.var 2) W := .var rfl (w_first _)
    have pick := F1.HasType.inst (F1.HasType.inst r (u_kind D)) (F1.HasKind.var (i := 0) rfl)
    exact .app (.app pick (identity_u _ _)) (.var rfl (.var rfl))
  | succ n ih => exact .app (.inst ih (u_kind D)) (identity_u _ _)

/-- All n give closed normal non-erasing operators with one use of r
and 3+n term arguments at that head. All have the exact F₁ type W → W. -/
theorem unbounded (n : Nat) : freeWidth (longOperator n) = 0 ∧
    redexes (longOperator n) = 0 ∧ nonErasing (longOperator n) = true ∧
    occurrences 2 (.app (chain n) (.var 1)) = 1 ∧
    headArity (.app (chain n) (.var 1)) = n + 3 ∧
    F1.HasType [] [] (longOperator n) (.arr W W) := by
  obtain ⟨a,b,c,d,e,f,g⟩ := chain_shape n
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [longOperator, freeWidth, b]
  · change redexes (.app (chain n) (.var 1)) = 0
    rw [app_redexes (chain_head n), c]
    rfl
  · simp [longOperator, nonErasing, uses, d, e, f]
  · simp [occurrences, g]
  · simp [headArity, a]
  · apply F1.HasType.lam (w_first [])
    apply F1.HasType.gen (k := .star)
    apply F1.HasType.gen (k := .star)
    apply F1.HasType.lam (F1.HasKind.var (i := 1) rfl)
    apply F1.HasType.lam (F1.HasKind.var (i := 0) rfl)
    exact .app (.inst (chain_first n) (F1.HasKind.var (i := 1) rfl)) (.var rfl (.var rfl))

end FrontierResearch.Lowering.OneUseSpine
