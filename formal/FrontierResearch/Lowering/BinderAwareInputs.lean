import FrontierResearch.Lowering.BinaryPresentation

/-!
# A binder-aware family of unary inputs

This file isolates the constructive repair suggested by the unary-boundary
experiment.  A finite operation `D` receives proper arguments.  Each argument
may mention a bound proper type `X`, apply a free unary constructor `F` to a
proper expression, and use arrows.  The same first-order expression keeps `D`
and `F` in scope while the universal over `X` remains explicit.

The result is deliberately a typed syntax lemma, not a claim about arbitrary
TLCA #4 sources.  `D` may be an arbitrary Fω constructor of first-order kind,
including one whose body depends on a genuinely higher-order ambient value.
-/
namespace FrontierResearch.Lowering.BinderAwareInputs

open Problem5 Problem5.Omega
open GenericInterfaceSelectors FiniteClients ProducersSyntax

/-! `arityKind k` is the first-order kind of a curried operation with `k`
proper arguments. -/

abbrev arityKind (k : Nat) : Kind := arrows k .star
abbrev unaryKind : Kind := arrows 1 .star

/-! The query language is intentionally small.  Every query is proper: it is
the bound `X`, a unary call `F q`, or an arrow of two queries. -/

inductive Query : Type where
  | bound : Query
  | apply : Query → Query
  | arrow : Query → Query → Query
  deriving DecidableEq, Repr

namespace Query

def eval (f x : Ty) : Query → Ty
  | .bound => x
  | .apply q => .app f (eval f x q)
  | .arrow q r => .arr (eval f x q) (eval f x r)

theorem eval_subst (q : Query) (f x : Ty) (s : Nat → Ty) :
    (eval f x q).subst s = eval (f.subst s) (x.subst s) q := by
  induction q with
  | bound => rfl
  | apply q ih => simp only [eval, Ty.subst, ih]
  | arrow q r ihq ihr => simp only [eval, Ty.subst, ihq, ihr]

theorem kind {d : List Kind} {f x : Ty}
    (hf : HasKind d f unaryKind) (hx : HasKind d x .star) :
    HasKind d (eval f x q) .star := by
  induction q with
  | bound => exact hx
  | apply q ih => exact .app hf ih
  | arrow q r ihq ihr => exact .arr ihq ihr

theorem firstKind {d : List Kind} {f x : Ty}
    (hf : F1.HasKind d f unaryKind) (hx : F1.HasKind d x .star) :
    F1.HasKind d (eval f x q) .star := by
  induction q with
  | bound => exact hx
  | apply q ih => exact .app hf ih
  | arrow q r ihq ihr => exact .arr ihq ihr

end Query

/-! Applying the operation to all its finite queries.  `applyVector` uses the
usual de Bruijn order, so this also covers the nullary case `k = 0`. -/

def call (d f x : Ty) (qs : Fin k → Query) : Ty :=
  applyVector d (fun i => Query.eval f x (qs i))

/-! In the first-order context `[D,F]`, index zero is `D` and index one is
the free unary `F`.  Under the displayed universal, their indices are one and
two and index zero is the bound proper `X`. -/

def template (k : Nat) (qs : Fin k → Query) : Ty :=
  .all .star (call (.var 1) (.var 2) (.var 0) qs)

/-! The exact Fω specialization in an arbitrary ambient context. -/

def specialize (d f : Ty) (qs : Fin k → Query) : Ty :=
  .all .star (call (d.rename Nat.succ) (f.rename Nat.succ) (.var 0) qs)

private theorem ofFn_congr {α : Type} (n : Nat) (u v : Fin n → α)
    (h : ∀ i, u i = v i) : List.ofFn u = List.ofFn v := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [List.ofFn_succ]
    congr 1
    · exact h 0
    · apply ih
      intro i
      exact h i.succ

theorem template_kind (qs : Fin k → Query) :
    F1.HasKind [arityKind k, unaryKind] (template k qs) .star := by
  apply F1.HasKind.all
  have kd : F1.HasKind [.star, arityKind k, unaryKind]
      (.var 1) (arityKind k) := .var rfl
  have kf : F1.HasKind [.star, arityKind k, unaryKind]
      (.var 2) unaryKind := .var rfl
  have kd' : F1.HasKind [.star, arityKind k, unaryKind] (.var 1)
      (arrows (List.ofFn (fun i => Query.eval (.var 2) (.var 0) (qs i))).length .star) := by
    simpa [arityKind] using kd
  apply apply_kind (args := List.ofFn (fun i => Query.eval (.var 2) (.var 0) (qs i))) kd'
  intro a ha
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
  exact Query.firstKind kf (.var rfl)

theorem specialize_kind {d : List Kind} {D F : Ty}
    (kD : HasKind d D (arityKind k)) (kF : HasKind d F unaryKind)
    (qs : Fin k → Query) :
    HasKind d (specialize D F qs) .star := by
  apply HasKind.all
  have kD' : HasKind (.star :: d) (D.rename Nat.succ) (arityKind k) :=
    omega_rename kD (fun {_ _} h => by simpa using h)
  have kF' : HasKind (.star :: d) (F.rename Nat.succ) unaryKind :=
    omega_rename kF (fun {_ _} h => by simpa using h)
  apply StateTransition.vector_kind kD'
  intro i
  exact Query.kind kF' (.var rfl)

theorem specialize_eq {D F : Ty} (qs : Fin k → Query) :
    (template k qs).subst (prefixSub [D,F]) = specialize D F qs := by
  unfold template specialize call
  change Ty.all .star
    ((applyVector (.var 1) (fun i => Query.eval (.var 2) (.var 0) (qs i))).subst
      (liftSub (prefixSub [D,F]))) = _
  rw [StateTransition.vector_sub]
  rw [show Ty.subst (liftSub (prefixSub [D,F])) (.var 1) = D.rename Nat.succ by rfl]
  unfold applyVector
  have each (i : Fin k) :
      Ty.subst (liftSub (prefixSub [D,F]))
          (Query.eval (.var 2) (.var 0) (qs i)) =
        Query.eval (F.rename Nat.succ) (.var 0) (qs i) := by
    rw [Query.eval_subst]
    rfl
  have argsEq := ofFn_congr k
    (fun i => Ty.subst (liftSub (prefixSub [D,F]))
      (Query.eval (.var 2) (.var 0) (qs i)))
    (fun i => Query.eval (F.rename Nat.succ) (.var 0) (qs i)) each
  rw [argsEq]

/-! A free higher-order ambient operation can be hidden inside `D` while its
kind remains first-order.  This example has one proper argument and uses a
free order-two `H : (★→★)→★` in the body of `D`. -/

def highD : Ty :=
  .abs .star (.app (.var 2) (.abs .star (.arr (.var 0) (.var 1))))

theorem highD_kind :
    HasKind [unaryKind, .arr (.arr .star .star) .star]
      highD (arityKind 1) := by
  apply HasKind.abs
  exact HasKind.app (.var rfl) (HasKind.abs (HasKind.arr (.var rfl) (.var rfl)))

def highQuery : Query := .arrow .bound (.apply .bound)

def repeatedQuery : Query :=
  .arrow (.apply .bound) (.apply (.apply .bound))

theorem high_family_kind :
    HasKind [unaryKind, .arr (.arr .star .star) .star]
      (specialize (k := 1) highD (.var 0) (fun _ : Fin 1 => highQuery)) .star := by
  apply specialize_kind (k := 1) highD_kind (.var rfl)

theorem repeated_family_kind :
    HasKind [unaryKind, .arr (.arr .star .star) .star]
      (specialize (k := 1) highD (.var 0) (fun _ : Fin 1 => repeatedQuery)) .star := by
  apply specialize_kind (k := 1) highD_kind (.var rfl)

end FrontierResearch.Lowering.BinderAwareInputs
