import FrontierResearch.Lowering.EndpointRecovery

/-! A live proper type can be passed to H by a constant unary constructor.
A single unary F₁ variable S then serves all such arguments, including ones
that contain locally bound variables. -/
namespace FrontierResearch.Lowering.ConstantQueries
open Problem5 Problem5.Omega ConversionCore

def constant (x : Ty) : Ty := .abs .star (x.rename Nat.succ)
def observe (h x : Ty) : Ty := .app h (constant x)
def forwardHead (s : Ty) : Ty :=
  .abs Rigid.unary (.app (s.rename Nat.succ) (.app (.var 0) Rigid.unitTy))
def backwardHead (h : Ty) : Ty :=
  .abs .star (observe (h.rename Nat.succ) (.var 0))

private theorem drop (x v : Ty) : instantiate (x.rename Nat.succ) v = x :=
  StateTransition.drop_rename x v

/-- One beta step eliminates a constant constructor at any argument. -/
theorem constant_at (x v : Ty) : Conv (.app (constant x) v) x := by
  apply Conv.beta.trans
  rw [drop]
  exact .refl

/-- Under any binders, H(λZ.X) maps back and forth with S X. X and the
ambient heads here are arbitrary raw constructors. -/
theorem forward_query (s x : Ty) : Conv (observe (forwardHead s) x) (.app s x) := by
  apply Conv.beta.trans
  change Conv (.app (instantiate (s.rename Nat.succ) (constant x))
    (.app (constant x) (instantiate Rigid.unitTy (constant x)))) (.app s x)
  rw [drop]
  exact .app .refl (constant_at _ _)

theorem backward_query (h x : Ty) : Conv (.app (backwardHead h) x) (observe h x) := by
  apply Conv.beta.trans
  change Conv (.app (instantiate (h.rename Nat.succ) x) (constant x)) (observe h x)
  rw [drop]
  exact .refl

/-- Replace the distinguished variable, leaving the outside context in place. -/
def replace (v : Ty) : Nat → Ty
  | 0 => v
  | i+1 => .var (i+1)

def forward := replace (forwardHead (.var 0))
def backward := replace (backwardHead (.var 0))

/-- Opening a recovered interface and projecting again expands S to λX.S X.
The composite is definable on all constructors, including proper types. -/
theorem composition (b : Ty) : Conv ((b.subst backward).subst forward)
    (b.subst (replace (.abs .star (.app (.var 1) (.var 0))))) := by
  rw [tySS]
  apply ConversionReflection.subst_congr
  intro i
  cases i with
  | zero => exact ConversionKeys.passes_conv 4 _
  | succ i => exact .refl

theorem forward_valid (tail : List Kind) :
    LocalSubstitution.Valid (Rigid.high :: tail) (Rigid.unary :: tail) forward := by
  intro i k lookup
  cases i with
  | zero =>
    cases lookup
    exact .abs (.app (.var (i := 1) rfl) (.app (.var rfl) (.all (.arr (.var rfl) (.var rfl)))))
  | succ i => exact .var (i := i+1) lookup

theorem backward_valid (tail : List Kind) :
    LocalSubstitution.Valid (Rigid.unary :: tail) (Rigid.high :: tail) backward := by
  intro i k lookup
  cases i with
  | zero =>
    cases lookup
    exact .abs (.app (.var (i := 1) rfl) (.abs (.var (i := 1) rfl)))
  | succ i => exact .var (i := i+1) lookup

end FrontierResearch.Lowering.ConstantQueries
