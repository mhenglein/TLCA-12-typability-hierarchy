import FrontierResearch.Problem5.Syntax

namespace FrontierResearch.Problem5.Omega

inductive Kind where
  | star
  | arr (dom cod : Kind)
  deriving DecidableEq, Repr

/-- Constructor variables use a separate de Bruijn index space from term variables. -/
inductive Ty where
  | var (index : Nat)
  | arr (dom cod : Ty)
  | all (k : Kind) (body : Ty)
  | abs (k : Kind) (body : Ty)
  | app (fn arg : Ty)
  deriving DecidableEq, Repr

def Ty.rename (r : Nat → Nat) : Ty → Ty
  | .var n => .var (r n)
  | .arr a b => .arr (a.rename r) (b.rename r)
  | .all k b => .all k (b.rename (upRen r))
  | .abs k b => .abs k (b.rename (upRen r))
  | .app f a => .app (f.rename r) (a.rename r)

def liftSub (s : Nat → Ty) : Nat → Ty
  | 0 => .var 0
  | n+1 => (s n).rename Nat.succ

def Ty.subst (s : Nat → Ty) : Ty → Ty
  | .var n => s n
  | .arr a b => .arr (a.subst s) (b.subst s)
  | .all k b => .all k (b.subst (liftSub s))
  | .abs k b => .abs k (b.subst (liftSub s))
  | .app f a => .app (f.subst s) (a.subst s)

def instantiate (body arg : Ty) : Ty := body.subst (fun | 0 => arg | n+1 => .var n)

inductive HasKind : List Kind → Ty → Kind → Prop where
  | var : d[i]? = some k → HasKind d (.var i) k
  | arr : HasKind d a .star → HasKind d b .star → HasKind d (.arr a b) .star
  | all : HasKind (k :: d) b .star → HasKind d (.all k b) .star
  | abs : HasKind (k :: d) b j → HasKind d (.abs k b) (.arr k j)
  | app : HasKind d f (.arr k j) → HasKind d a k → HasKind d (.app f a) j

/-- Constructor beta-convertibility. Subject terms never undergo a conversion rule. -/
inductive Conv : Ty → Ty → Prop where
  | refl : Conv a a
  | sym : Conv a b → Conv b a
  | trans : Conv a b → Conv b c → Conv a c
  | beta : Conv (.app (.abs k b) a) (instantiate b a)
  | arr : Conv a c → Conv b d → Conv (.arr a b) (.arr c d)
  | all : Conv a b → Conv (.all k a) (.all k b)
  | abs : Conv a b → Conv (.abs k a) (.abs k b)
  | app : Conv f g → Conv a b → Conv (.app f a) (.app g b)

/-- Implicit constructor generalization and instantiation preserve the pure subject. -/
inductive HasType : List Kind → List Ty → Term → Ty → Prop where
  | var : g[i]? = some a → HasKind d a .star → HasType d g (.var i) a
  | lam : HasKind d a .star → HasType d (a :: g) m b → HasType d g (.lam m) (.arr a b)
  | app : HasType d g f (.arr a b) → HasType d g u a → HasType d g (.app f u) b
  | gen : HasType (k :: d) (g.map (Ty.rename Nat.succ)) m b → HasType d g m (.all k b)
  | inst : HasType d g m (.all k b) → HasKind d a k → HasType d g m (instantiate b a)
  | conv : HasType d g m a → Conv a b → HasKind d b .star → HasType d g m b

def Typable (m : Term) : Prop := ∃ d g a, (∀ t ∈ g, HasKind d t .star) ∧ HasType d g m a

theorem polymorphicIdentity :
    HasType [] [] Term.identity (.all .star (.arr (.var 0) (.var 0))) :=
  .gen (.lam (.var rfl) (.var rfl (.var rfl)))

theorem higherKindIdentity : HasKind [] (.abs (.arr .star .star) (.var 0))
    (.arr (.arr .star .star) (.arr .star .star)) := .abs (.var rfl)

end FrontierResearch.Problem5.Omega
