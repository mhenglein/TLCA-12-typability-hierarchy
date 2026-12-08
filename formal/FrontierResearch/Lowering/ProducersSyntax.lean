import FrontierResearch.Lowering.FiniteInstances

/-! An observation records all arguments needed to turn a constructor of kind
κ into a proper type. Each argument has a checked closed Fω kind. A source
quantifier binds one constructor; its target binds one ordinary type per
observation. The type syntax records exactly which binder each column belongs
to, including beneath nested quantifiers. -/
namespace FrontierResearch.Lowering.ProducersSyntax

open Problem5 Problem5.Omega
open FiniteClients (renameDepth liftSubN prefixSub oneSub)
open ConversionCore (tySR tyRS tyIdentity)

private theorem omega_rename (h : HasKind d t k) {r : Nat → Nat}
    (env : ∀ {i j}, d[i]? = some j → e[r i]? = some j) : HasKind e (t.rename r) k := by
  have lift {d e : List Kind} {r : Nat → Nat} {a : Kind}
      (v : ∀ {i j}, d[i]? = some j → e[r i]? = some j) :
      ∀ {i j}, (a :: d)[i]? = some j → (a :: e)[upRen r i]? = some j := by
    intro i j hi
    cases i with
    | zero => exact hi
    | succ i => exact v hi
  induction h generalizing e r with
  | var hv => exact .var (env hv)
  | arr _ _ ia ib => exact .arr (ia env) (ib env)
  | all _ ih => exact .all (ih (lift env))
  | abs _ ih => exact .abs (ih (lift env))
  | app _ _ ih ia => exact .app (ih env) (ia env)

theorem omega_closed (h : HasKind [] t k) : HasKind d t k := by
  simpa only [ConversionNormal.renameId] using omega_rename (e := d) (r := id) h (by simp)

private theorem first_shift (h : F1.HasKind d t k) : F1.HasKind (j :: d) (t.rename Nat.succ) k := by
  rw [← ConversionNormal.substVarRename]
  exact F1.Boundary.kind_subst h (fun {_ _} hi _ => .var hi)

private theorem first_shift_many (h : F1.HasKind d t k) (n : Nat) :
    F1.HasKind (List.replicate n .star ++ d) (renameDepth n t) k := by
  induction n with
  | zero => exact h
  | succ n ih => simpa only [List.replicate_succ, List.cons_append, renameDepth] using first_shift (j := .star) ih

/-- A complete application from kind k to ★ whose arguments are closed. -/
inductive Observation : Kind → Type where
  | done : Observation .star
  | arg (a : Ty) (kind : HasKind [] a j) (rest : Observation k) : Observation (.arr j k)

def Observation.apply : Observation k → Ty → Ty
  | .done, t => t
  | .arg a _ rest, t => rest.apply (.app t a)

theorem Observation.kinding (o : Observation k) (hf : HasKind d f k) :
    HasKind d (o.apply f) .star := by
  induction o generalizing f with
  | done => exact hf
  | arg a ha rest ih => exact ih (.app hf (omega_closed ha))

theorem Observation.apply_subst (o : Observation k) (f : Ty) (s : Nat → Ty) :
    (o.apply f).subst s = o.apply (f.subst s) := by
  induction o generalizing f with
  | done => rfl
  | arg a ha _ ih => simp only [Observation.apply, ih, Ty.subst, Shared.closed_omega_sub ha]

structure Binder where
  kind : Kind
  count : Nat
  atColumn : Fin count → Observation kind

abbrev scalar : Binder := ⟨.star, 1, fun _ => .done⟩

inductive Side where | source | target

def Binder.width (b : Binder) : Side → Nat
  | .source => 1
  | .target => b.count

def Binder.wrap (b : Binder) : Side → Ty → Ty
  | .source, t => .all b.kind t
  | .target, t => Finite.closeSlots b.count t

def kinds : Side → List Binder → List Kind
  | _, [] => []
  | .source, b :: w => b.kind :: kinds .source w
  | .target, b :: w => List.replicate b.count .star ++ kinds .target w

/-- Variables name an observed result of a particular enclosing binder. -/
inductive Column : List Binder → Type where
  | here (i : Fin b.count) : Column (b :: w)
  | there : Column w → Column (b :: w)

def Column.realize (s : Side) : Column w → Ty
  | .here (b := b) i => match s with
    | .source => (b.atColumn i).apply (.var 0)
    | .target => .var i.val
  | .there (b := b) v => renameDepth (b.width s) (v.realize s)

private theorem Column.kinding (i : Column w) :
    HasKind (kinds .source w) (i.realize .source) .star ∧
    F1.HasKind (kinds .target w) (i.realize .target) .star := by
  induction i with
  | @here b w j =>
    refine ⟨(b.atColumn j).kinding (.var rfl), .var ?_⟩
    change (List.replicate b.count Kind.star ++ kinds .target w)[j.val]? = some .star
    rw [List.getElem?_append_left (by simp)]
    simp [j.isLt]
  | @there w b v ih =>
    exact ⟨omega_rename (r := Nat.succ) ih.1 (fun {_ _} hv => hv), first_shift_many ih.2 b.count⟩

/-- Types of the source fragment. A quantified body can mention any enclosing
column or another nested quantifier. Closed F₁ proper types may be imported. -/
inductive Code : List Binder → Type where
  | fixed (a : Ty) (kind : F1.HasKind [] a .star) : Code w
  | var : Column w → Code w
  | arr : Code w → Code w → Code w
  | all (b : Binder) : Code (b :: w) → Code w

def Code.realize (s : Side) : Code w → Ty
  | .fixed a _ => a
  | .var i => i.realize s
  | .arr a b => .arr (a.realize s) (b.realize s)
  | .all b a => b.wrap s (a.realize s)

theorem Code.kinding (a : Code w) :
    HasKind (kinds .source w) (a.realize .source) .star ∧
    F1.HasKind (kinds .target w) (a.realize .target) .star := by
  induction a with
  | fixed _ h => exact ⟨F1.Embedding.hasKind_embed (Shared.closed_kind h), Shared.closed_kind h⟩
  | var i => exact i.kinding
  | arr _ _ ia ib => exact ⟨.arr ia.1 ib.1, .arr ia.2 ib.2⟩
  | all b _ ih => exact ⟨.all ih.1, FiniteClients.closeSlots_kind ih.2⟩

def liftRen (r : Column u → Column v) : Column (b :: u) → Column (b :: v)
  | .here i => .here i
  | .there i => .there (r i)

def Code.rename (r : Column u → Column v) : Code u → Code v
  | .fixed a h => .fixed a h
  | .var i => .var (r i)
  | .arr a b => .arr (a.rename r) (b.rename r)
  | .all f a => .all f (a.rename (liftRen r))

def liftAssignment (σ : Column u → Code v) : Column (b :: u) → Code (b :: v)
  | .here i => .var (.here i)
  | .there i => (σ i).rename Column.there

def Code.substitute (σ : Column u → Code v) : Code u → Code v
  | .fixed a h => .fixed a h
  | .var i => σ i
  | .arr a b => .arr (a.substitute σ) (b.substitute σ)
  | .all f a => .all f (a.substitute (liftAssignment σ))

def assign (out : Fin b.count → Code w) : Column (b :: w) → Code w
  | .here i => out i
  | .there i => .var i

private theorem shift_sub (t : Ty) (n : Nat) (r : Nat → Ty) :
    (renameDepth n t).subst r = t.subst (fun i => r (i + n)) := by
  induction n generalizing r with
  | zero => rfl
  | succ n ih => simp only [renameDepth, tySR, ih, Nat.add_succ]

private theorem shift_lift (t : Ty) (n : Nat) (r : Nat → Ty) :
    (renameDepth n t).subst (liftSubN n r) = renameDepth n (t.subst r) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change ((renameDepth n t).rename Nat.succ).subst (liftSub (liftSubN n r)) =
      (renameDepth n (t.subst r)).rename Nat.succ
    rw [tySR]
    exact (tyRS (renameDepth n t) (liftSubN n r) Nat.succ).symm.trans
      (congrArg (Ty.rename Nat.succ) ih)

private theorem lift_local (r : Nat → Ty) {n i : Nat} (hi : i < n) :
    liftSubN n r i = .var i := by
  induction n generalizing i with
  | zero => exact (Nat.not_lt_zero _ hi).elim
  | succ n ih =>
    cases i with
    | zero => rfl
    | succ i => simp only [liftSubN, liftSub, ih (Nat.lt_of_succ_lt_succ hi), Ty.rename]

private theorem telescope_sub (n : Nat) (a : Ty) (s : Nat → Ty) :
    (Finite.closeSlots n a).subst s = Finite.closeSlots n (a.subst (liftSubN n s)) := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih => simp only [Finite.closeSlots, ih, Ty.subst, liftSubN]

private theorem wrap_sub (b : Binder) (s : Side) (a : Ty) (r : Nat → Ty) :
    (b.wrap s a).subst r = b.wrap s (a.subst (liftSubN (b.width s) r)) := by
  cases s with
  | source => rfl
  | target => exact telescope_sub _ _ _

private theorem here_lift (s : Side) (b : Binder) (i : Fin b.count) (r : Nat → Ty) :
    ((Column.here (w := w) i).realize s).subst (liftSubN (b.width s) r) =
      (Column.here (w := v) i).realize s := by
  cases s with
  | source => exact (b.atColumn i).apply_subst _ _
  | target => exact lift_local r i.isLt

private theorem realize_rename (a : Code u) (s : Side) (f : Column u → Column v)
    (r : Nat → Ty) (h : ∀ i, (i.realize s).subst r = (f i).realize s) :
    (a.realize s).subst r = (a.rename f).realize s := by
  induction a generalizing v r with
  | fixed _ hk => exact Shared.closed_sub hk r
  | var i => exact h i
  | arr _ _ ia ib => simp only [Code.realize, Code.rename, Ty.subst, ia f r h, ib f r h]
  | all b a ih =>
    rw [Code.realize, wrap_sub]
    apply congrArg (b.wrap s)
    apply ih
    intro i
    cases i with
    | here i => exact here_lift s b i r
    | there i => exact (shift_lift _ _ _).trans (congrArg (renameDepth _) (h i))

theorem realize_weaken (a : Code u) (s : Side) (b : Binder) :
    (a.rename (Column.there (b := b))).realize s = renameDepth (b.width s) (a.realize s) := by
  have wk (t : Ty) : t.subst (fun i => Ty.var (i + b.width s)) = renameDepth (b.width s) t :=
    (shift_sub t (b.width s) Ty.var).symm.trans (tyIdentity _)
  exact (realize_rename a s Column.there _ (fun i => wk (i.realize s))).symm.trans (wk _)

private theorem wrap_conv (b : Binder) (s : Side) (h : Conv a c) :
    Conv (b.wrap s a) (b.wrap s c) := by
  cases s with
  | source => exact .all h
  | target =>
    change Conv (Finite.closeSlots b.count a) (Finite.closeSlots b.count c)
    generalize b.count = n
    induction n generalizing a c with
    | zero => exact h
    | succ n ih => exact ih (.all h)

private theorem shift_conv (n : Nat) (h : Conv a c) :
    Conv (renameDepth n a) (renameDepth n c) := by
  induction n with
  | zero => exact h
  | succ _ ih => exact ConversionNormal.convRename ih Nat.succ

/-- Conversion on observed components extends under every enclosing binder.
A source high application may only be convertible to its advertised output. -/
theorem realize_substitute (a : Code u) (s : Side) (f : Column u → Code v)
    (r : Nat → Ty) (h : ∀ i, Conv ((i.realize s).subst r) ((f i).realize s)) :
    Conv ((a.realize s).subst r) ((a.substitute f).realize s) := by
  induction a generalizing v r with
  | fixed _ hk => rw [Code.realize, Shared.closed_sub hk]; exact .refl
  | var i => exact h i
  | arr _ _ ia ib => exact .arr (ia f r h) (ib f r h)
  | all b a ih =>
    rw [Code.realize, wrap_sub]
    apply wrap_conv b s
    apply ih
    intro i
    cases i with
    | here i => rw [here_lift]; exact .refl
    | there i =>
      change Conv ((renameDepth _ _).subst (liftSubN _ r))
        (((f i).rename Column.there).realize s)
      rw [shift_lift, realize_weaken]
      exact shift_conv _ (h i)

theorem undo_prefix (t : Ty) (args : List Ty) :
    (renameDepth args.length t).subst (prefixSub args) = t := by
  rw [shift_sub]
  have atTail (i : Nat) : prefixSub args (i + args.length) = Ty.var i := by
    induction args with
    | nil => rfl
    | cons a args ih => exact ih
  simp only [atTail, tyIdentity]

theorem first_prefix (values : Fin n → Ty) (i : Fin n) :
    prefixSub (List.ofFn values) i.val = values i := by
  have h := FiniteClients.prefixSub_map_get id (List.ofFn values) ⟨i.val, by simp⟩
  simpa using h

end FrontierResearch.Lowering.ProducersSyntax
