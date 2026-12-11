import FrontierResearch.Lowering.ProducersSyntax
import FrontierResearch.Lowering.ConversionNormal

/-! Scoped proper holes for the general finite representation.

`ArrowObservationAlgebra` treats a proper coefficient as an opaque leaf.  This
file isolates the extra invariant needed when a coefficient is cut below one
or more binders: a hole is renamed to the current scope, and an application
may expose only a rigid variable/application head.  The latter restriction is
necessary; replacing an arbitrary application head hole by an abstraction
would create a beta redex.
-/
namespace FrontierResearch.Lowering.ScopedShells

open Problem5 Problem5.Omega ConversionNormal FiniteClients

/-! A shell contains ordinary type constructors and scoped holes.  `bound` and
`outer` are rigid variable heads.  The `Safe` predicate below permits an
application only when its head is built from those rigid heads. -/
inductive Shell (n : Nat) where
  | hole (i : Fin n)
  | bound (i : Nat)
  | outer (i : Nat)
  | arr (left right : Shell n)
  | all (k : Kind) (body : Shell n)
  | abs (k : Kind) (body : Shell n)
  | app (head arg : Shell n)

mutual

  def Rigid : Shell n → Prop
    | .bound _ => True
    | .outer _ => True
    | .app head arg => Rigid head ∧ Safe arg
    | .hole _ | .arr _ _ | .all _ _ | .abs _ _ => False

  def Safe : Shell n → Prop
    | .hole _ | .bound _ | .outer _ => True
    | .arr left right => Safe left ∧ Safe right
    | .all _ body | .abs _ body => Safe body
    | .app head arg => Rigid head ∧ Safe arg

end

theorem rigid_safe {s : Shell n} (h : Rigid s) : Safe s := by
  induction s with
  | hole => cases h
  | bound => trivial
  | outer => trivial
  | arr left right => cases h
  | all k body => cases h
  | abs k body => cases h
  | app head arg ihHead ihArg =>
    exact ⟨h.1, h.2⟩

/-! `depth` counts binders introduced by the shell.  A hole is therefore
shifted before it is inserted.  An outer variable is shifted in the same way
when a shell occurs below a binder. -/
def ScopedAt : Nat → Shell n → Prop
  | _depth, .hole _ => True
  | depth, .bound i => i < depth
  | _depth, .outer _ => True
  | depth, .arr left right => ScopedAt depth left ∧ ScopedAt depth right
  | depth, .all _ body | depth, .abs _ body => ScopedAt (depth + 1) body
  | depth, .app head arg => ScopedAt depth head ∧ ScopedAt depth arg

def Shell.runWith (s : Shell n) (depth : Nat) (holes : Fin n → Ty)
    (outer : Nat → Ty) : Ty :=
  match s with
  | .hole i => renameDepth depth (holes i)
  | .bound i => .var i
  | .outer i => renameDepth depth (outer i)
  | .arr left right => .arr (left.runWith depth holes outer) (right.runWith depth holes outer)
  | .all k body => .all k (body.runWith (depth + 1) holes outer)
  | .abs k body => .abs k (body.runWith (depth + 1) holes outer)
  | .app head arg => .app (head.runWith depth holes outer) (arg.runWith depth holes outer)

def Shell.run (s : Shell n) (depth : Nat) (holes : Fin n → Ty) : Ty :=
  match s with
  | .hole i => renameDepth depth (holes i)
  | .bound i => .var i
  | .outer i => .var (depth + i)
  | .arr left right => .arr (left.run depth holes) (right.run depth holes)
  | .all k body => .all k (body.run (depth + 1) holes)
  | .abs k body => .abs k (body.run (depth + 1) holes)
  | .app head arg => .app (head.run depth holes) (arg.run depth holes)

/-- A hole may be any proper Fω type.  No first-order restriction is imposed
on the coefficient; only its normality is needed for the beta-safety theorem
below. -/
structure ProperHole (ctx : List Kind) where
  raw : Ty
  kind : HasKind ctx raw .star
  normal : BetaNormal raw

def Shell.runProper (s : Shell n) (depth : Nat)
    (holes : Fin n → ProperHole ctx) : Ty :=
  s.run depth (fun i => (holes i).raw)

theorem renameDepth_normal {t : Ty} (normal : BetaNormal t) (depth : Nat) :
    BetaNormal (renameDepth depth t) := by
  induction depth with
  | zero => exact normal
  | succ depth ih =>
    simpa only [renameDepth] using normalRename ih Nat.succ

private theorem renameDepth_subst (t : Ty) (depth : Nat) (sub : Nat → Ty) :
    (renameDepth depth t).subst (liftSubN depth sub) =
      renameDepth depth (t.subst sub) := by
  induction depth with
  | zero => rfl
  | succ depth ih =>
    simp only [renameDepth, liftSubN, ConversionCore.tySR, ← ih,
      ConversionCore.tyRS]
    rfl

private theorem liftSubN_at_lt (depth i : Nat) (sub : Nat → Ty) (bound : i < depth) :
    liftSubN depth sub i = .var i := by
  induction depth generalizing i with
  | zero => omega
  | succ depth ih =>
    cases i with
    | zero => rfl
    | succ i =>
      have bound' : i < depth := by omega
      simpa only [liftSubN, liftSub, Ty.rename, Nat.succ_eq_add_one] using congrArg (Ty.rename Nat.succ)
        (ih i bound')

theorem runWith_subst {s : Shell n} (scopeOk : ScopedAt depth s)
    (holes : Fin n → Ty) (outer : Nat → Ty) (sub : Nat → Ty) :
    (s.runWith depth holes outer).subst (liftSubN depth sub) =
      s.runWith depth (fun i => (holes i).subst sub)
        (fun i => (outer i).subst sub) := by
  induction s generalizing depth holes outer sub with
  | hole i =>
    exact renameDepth_subst (holes i) depth sub
  | bound i =>
    simp only [Shell.runWith, Ty.subst]
    exact liftSubN_at_lt depth i sub scopeOk
  | outer i =>
    exact renameDepth_subst (outer i) depth sub
  | arr left right ihLeft ihRight =>
    simp only [Shell.runWith, Ty.subst]
    rw [ihLeft scopeOk.1 holes outer sub, ihRight scopeOk.2 holes outer sub]
  | all k body ih =>
    simp only [Shell.runWith, Ty.subst]
    exact congrArg (Ty.all k) (ih scopeOk holes outer sub)
  | abs k body ih =>
    simp only [Shell.runWith, Ty.subst]
    exact congrArg (Ty.abs k) (ih scopeOk holes outer sub)
  | app head arg ihHead ihArg =>
    simp only [Shell.runWith, Ty.subst]
    rw [ihHead scopeOk.1 holes outer sub, ihArg scopeOk.2 holes outer sub]

/-! The syntax-level head invariant is enough to exclude beta redexes. -/
theorem run_not_abs {s : Shell n} (rigid : Rigid s) (depth : Nat)
    (holes : Fin n → Ty) : ∀ k b, s.run depth holes ≠ .abs k b := by
  cases s with
  | hole i => cases rigid
  | bound i =>
    intro k b eq
    cases eq
  | outer i =>
    intro k b eq
    cases eq
  | arr left right => cases rigid
  | all k body => cases rigid
  | abs k body => cases rigid
  | app head arg =>
    intro k b eq
    cases eq

/-! Replacing beta-normal holes preserves beta normality through every
scoped constructor, including binders and rigid higher-kind heads. -/
theorem run_normal {s : Shell n} (safe : Safe s) (depth : Nat)
    (holes : Fin n → Ty) (normal : ∀ i, BetaNormal (holes i)) :
    BetaNormal (s.run depth holes) := by
  induction s generalizing depth holes with
  | hole i => exact renameDepth_normal (normal i) depth
  | bound i => exact .var
  | outer i => exact .var
  | arr left right ihLeft ihRight =>
    exact .arr (ihLeft safe.1 depth holes normal)
      (ihRight safe.2 depth holes normal)
  | all k body ih => exact .all (ih safe (depth + 1) holes normal)
  | abs k body ih => exact .abs (ih safe (depth + 1) holes normal)
  | app head arg ihHead ihArg =>
    exact .app
      (ihHead (rigid_safe safe.1) depth holes normal)
      (ihArg safe.2 depth holes normal)
      (run_not_abs safe.1 depth holes)

theorem runProper_normal {s : Shell n} (safe : Safe s) (depth : Nat)
    (holes : Fin n → ProperHole ctx) :
    BetaNormal (s.runProper depth holes) := by
  exact run_normal safe depth (fun i => (holes i).raw)
    (fun i => (holes i).normal)

/-! The scope discipline is observable directly on a shell with a hole under a
universal binder and a rigid local head. -/
def scopedExample : Shell 1 :=
  .all (.arr .star .star) (.arr (.hole 0) (.app (.bound 0) (.hole 0)))

theorem scopedExample_kind (h : HasKind ctx t .star) :
    HasKind ctx (scopedExample.run 0 (fun _ => t)) .star := by
  have under : HasKind ((Kind.arr .star .star) :: ctx) (t.rename Nat.succ) .star :=
    ProducersSyntax.omega_rename h (fun {_ _} look => look)
  exact .all (.arr under (.app (.var rfl) under))

theorem scopedExample_safe : Safe scopedExample := by
  simp [scopedExample, Safe, Rigid]

theorem scopedExample_scoped : ScopedAt 0 scopedExample := by
  simp [scopedExample, ScopedAt]

theorem scopedExample_subst (t : Ty) (sub : Nat → Ty) :
    (scopedExample.runWith 0 (fun _ => t) (fun i => Ty.var i)).subst sub =
      scopedExample.runWith 0 (fun _ => t.subst sub)
        (fun i => (Ty.var i).subst sub) := by
  simpa only [liftSubN, Nat.zero_add] using
    (runWith_subst scopedExample_scoped (fun _ => t) (fun i => Ty.var i) sub)

theorem scopedExample_run (t : Ty) (normal : BetaNormal t) :
    BetaNormal (scopedExample.run 0 (fun _ => t)) := by
  exact run_normal scopedExample_safe 0 (fun _ => t) (fun _ => normal)

/-! An arbitrary hole in function position is unsound.  This is the smallest
kernel-checked obstruction to dropping the rigid-head condition. -/
def unrestrictedHeadHole : Shell 1 :=
  .app (.hole 0) (.bound 0)

theorem unrestrictedHeadHole_not_safe : ¬ Safe unrestrictedHeadHole := by
  intro h
  exact unrestrictedHeadHole_not_safe_aux h
where
  unrestrictedHeadHole_not_safe_aux : Safe unrestrictedHeadHole → False := by
    intro h
    simpa [unrestrictedHeadHole, Safe, Rigid] using h.1

theorem unrestricted_head_hole_counterexample :
    ¬ BetaNormal (.app (.abs .star (.var 0)) (.var 0)) := by
  intro normal
  cases normal with
  | app _ _ noAbs => exact noAbs .star (.var 0) rfl

end FrontierResearch.Lowering.ScopedShells
