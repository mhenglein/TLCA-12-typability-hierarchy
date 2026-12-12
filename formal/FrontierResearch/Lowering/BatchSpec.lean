import FrontierResearch.Lowering.RoundPairSelf

/-! A fixed normal operator applied separately to a family of normal inputs.
The final receiver and other free variables have type bottom. -/
namespace FrontierResearch.Lowering.BatchSpec
open Problem5 Problem5.Omega Subject SingleRedex FixedOperator
open CriticalDemands (context)
open FreeHeadLowering (bottom)
open NormalHead (Develop)
open CriticalPositiveCall (declaration)

/-- The two tests are independent. A lambda is active when its parameter
is used in operator position. Substitution of I detects this on normal terms. -/
def Active : Term → Prop
  | .lam c => redexes (inst c Term.identity) ≠ 0
  | _ => False

def Returns : Term → Prop
  | .lam (.lam _) => True
  | _ => False

def Ready (b v : Term) : Prop :=
  redexes v = 0 ∧ ∃ w, Develop (inst b v) w ∧ redexes w = 0

def Once (i : Nat) (t : Term) : Prop := ∃ a, t = .app (.var i) a

/-- Restrictions imposed by one input on all calls in the operator body. -/
def Limits (v : Term) (i : Nat) : Term → Prop
  | .var _ => True
  | .lam c => Limits v (i+1) c
  | .app f a =>
    Limits v i f ∧ Limits v i a ∧
    (Returns v → ¬ Once i f) ∧
    (f = .var i → Active v →
      (∀ c, a ≠ .lam c) ∧ a ≠ .var i ∧ (Returns v → ¬ Once i a))

abbrev unary := Kind.arr .star .star

/-- A single unknown result, for inputs forcing both restrictions at once. -/
abbrev fixed := Ty.arr bottom (.var 0)

/-- A result depending on the argument type. -/
abbrev flexible := Ty.all .star (.arr (.var 0) (.app (.var 1) (.var 0)))

/-- A chain of calls, each taking F A to F (G A). F is bound before G. -/
abbrev mixed := Ty.all .star
  (.arr (.app (.var 2) (.var 0)) (.app (.var 2) (.app (.var 1) (.var 0))))

/-- The declaration p can take this particular input when used under
the outer let binder. No type is prescribed for the result. -/
def Serves (n : Nat) (p : Ty) (v : Term) : Prop :=
  ∀ {f : Term}, F1.HasType [] (p :: context n) f p →
    ∃ t, F1.HasType [] (p :: context n) (.app f (rename Nat.succ v)) t

end FrontierResearch.Lowering.BatchSpec
