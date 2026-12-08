namespace FrontierResearch.Problem5

/-- Curry-style subjects. Index 0 refers to the nearest term binder. -/
inductive Term where
  | var (index : Nat)
  | lam (body : Term)
  | app (fn arg : Term)
  deriving DecidableEq, Repr

namespace Term
def identity : Term := .lam (.var 0)
def two : Term := .lam (.lam (.app (.var 1) (.app (.var 1) (.var 0))))
def kestrel : Term := .lam (.lam (.var 1))
def twoTwoK : Term := .app (.app two two) kestrel
def selfApp : Term := .lam (.app (.var 0) (.var 0))
/-- λf g h. h (f g) (g f), a control for the two-variable cycle. -/
def mutualApps : Term := .lam (.lam (.lam
  (.app (.app (.var 0) (.app (.var 2) (.var 1))) (.app (.var 1) (.var 2)))))
end Term

/-- Extend a de Bruijn renaming under one binder. -/
def upRen (r : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => r n + 1
end FrontierResearch.Problem5
