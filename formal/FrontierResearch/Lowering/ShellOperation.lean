import FrontierResearch.Lowering.ScopedShells
import FrontierResearch.Lowering.GenericInterfaceSelectors
import FrontierResearch.Lowering.BinaryPresentation

/-! Turning a scoped shell into an actual Fω operation.

The shell language keeps holes separate from the ambient de Bruijn variables.
At the operation boundary we open the holes at fresh ★ variables, shift the
ambient variables past those holes, and abstract the fresh variables.  The
substitution theorem for scoped shells then gives the β-correctness statement
for every input vector, including holes below nested binders.
-/
namespace FrontierResearch.Lowering.ShellOperation

open Problem5 Problem5.Omega
open ScopedShells GenericInterfaceSelectors BinaryPresentation
open FiniteClients ProducersSyntax

/-! The fresh variables are the n innermost variables.  The ambient variables
are shifted past them before the shell is abstracted. -/

def opened (s : Shell n) (outer : Nat → Ty) : Ty :=
  s.runWith 0 (fun i => .var i.val)
    (fun i => renameDepth n (outer i))

def operation (s : Shell n) (outer : Nat → Ty) : Ty :=
  abstractArgs n (opened s outer)

private theorem arrows_succ (n : Nat) (k : Kind) :
    GenericInterfaceSelectors.arrows (n + 1) k =
      .arr .star (GenericInterfaceSelectors.arrows n k) := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih =>
    change GenericInterfaceSelectors.arrows (n + 1) (.arr .star k) =
      .arr .star (GenericInterfaceSelectors.arrows (n + 1) k)
    rw [ih (k := .arr .star k)]
    rfl

private theorem arrows_operationKind (n : Nat) :
    GenericInterfaceSelectors.arrows n .star =
      BinaryPresentation.operationKind n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show GenericInterfaceSelectors.arrows (n + 1) .star =
        .arr .star (GenericInterfaceSelectors.arrows n .star) from
          arrows_succ n .star, ih]
    rfl

private theorem abstract_kind_omega {n : Nat}
    (h : HasKind (List.replicate n .star ++ d) t k) :
    HasKind d (abstractArgs n t)
      (GenericInterfaceSelectors.arrows n k) := by
  induction n generalizing d t k with
  | zero => simpa [abstractArgs, GenericInterfaceSelectors.arrows] using h
  | succ n ih =>
    apply ih (d := d) (t := .abs .star t) (k := .arr .star k)
    apply HasKind.abs
    simpa only [List.replicate_succ, List.cons_append] using h

/-- A proper open body gives the expected first-order operation kind.  The
kind premise is explicit: deriving it from a larger semantic typing proof is
a separate shell-specific obligation. -/
theorem operation_kind {s : Shell n} {outer : Nat → Ty}
    (bodyKind : HasKind (List.replicate n .star ++ d)
      (opened s outer) .star) :
    HasKind d (operation s outer)
      (BinaryPresentation.operationKind n) := by
  have h := abstract_kind_omega bodyKind
  simpa only [operation, arrows_operationKind] using h

private theorem opened_subst {s : Shell n} (scopeOk : ScopedAt 0 s)
    (outer : Nat → Ty) (v : Fin n → Ty) :
    (opened s outer).subst (prefixSub (List.ofFn v)) =
      s.runWith 0 v outer := by
  have shellSub := ScopedShells.runWith_subst scopeOk
    (fun i : Fin n => .var i.val)
    (fun i : Nat => renameDepth n (outer i))
    (prefixSub (List.ofFn v))
  have holes :
      (fun i : Fin n => (Ty.var i.val).subst (prefixSub (List.ofFn v))) = v := by
    funext i
    exact ProducersSyntax.first_prefix v i
  have ambient :
      (fun i : Nat => (renameDepth n (outer i)).subst
        (prefixSub (List.ofFn v))) = outer := by
    funext i
    simpa only [List.length_ofFn] using
      (ProducersSyntax.undo_prefix (outer i) (List.ofFn v))
  simpa only [opened, liftSubN, holes, ambient] using shellSub

/-- Applying the abstracted operation to any vector of types recovers the
original filled shell up to β-conversion.  `runWith_subst` handles all nested
binders in the shell, while `apply_abstract` supplies the β steps at the n
fresh operation arguments. -/
theorem operation_apply {s : Shell n} (scopeOk : ScopedAt 0 s)
    (outer : Nat → Ty) (v : Fin n → Ty) :
    Conv (applyVector (operation s outer) v) (s.runWith 0 v outer) := by
  have beta := GenericInterfaceSelectors.apply_abstract
    (List.ofFn v) (opened s outer)
  rw [List.length_ofFn] at beta
  exact beta.trans (opened_subst scopeOk outer v ▸ Conv.refl)

/-! A positive shell with a genuinely higher-kind bound constructor.  The
bound variable has kind ★→★; the hole remains a proper ★ type under that
unary binder.  This example is independent of `ScopedShells.scopedExample`.
-/

def unaryBoundShell : Shell 1 :=
  .all (.arr .star .star)
    (.arr (.hole 0) (.app (.bound 0) (.hole 0)))

theorem unaryBoundShell_safe : Safe unaryBoundShell := by
  simp [unaryBoundShell, Safe, Rigid]

theorem unaryBoundShell_scoped : ScopedAt 0 unaryBoundShell := by
  simp [unaryBoundShell, ScopedAt]

theorem unaryBoundShell_body_kind :
    HasKind [Kind.star]
      (opened unaryBoundShell (fun _ => Ty.var 0)) .star := by
  change HasKind [Kind.star]
    (.all (.arr .star .star)
      (.arr (.var 1) (.app (.var 0) (.var 1)))) .star
  apply HasKind.all
  apply HasKind.arr
  · exact .var (by rfl)
  · apply HasKind.app
    · exact .var (by rfl)
    · exact .var (by rfl)

def unaryBoundOperation : Ty :=
  operation unaryBoundShell (fun _ => Ty.var 0)

theorem unaryBoundOperation_kind :
    HasKind [] unaryBoundOperation (BinaryPresentation.operationKind 1) := by
  exact operation_kind unaryBoundShell_body_kind

theorem unaryBoundOperation_positive (t : Ty) :
    Conv (applyVector unaryBoundOperation (fun _ : Fin 1 => t))
      (unaryBoundShell.runWith 0 (fun _ : Fin 1 => t)
        (fun i => Ty.var i)) := by
  exact operation_apply unaryBoundShell_scoped (fun i => Ty.var i)
    (fun _ : Fin 1 => t)

end FrontierResearch.Lowering.ShellOperation
