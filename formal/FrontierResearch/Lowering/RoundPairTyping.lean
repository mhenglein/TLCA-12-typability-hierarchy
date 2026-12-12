import FrontierResearch.Lowering.CriticalPositive
import FrontierResearch.Lowering.UniformArrowOperand

/-! Two parallel developments. A result variable keeps its actual type.
For an operator available at the start of round two, the normal body
determines whether its argument can have a fresh type. -/
namespace FrontierResearch.Lowering.RoundPairTyping

open Problem5 Problem5.Omega Subject SingleRedex FixedOperator
open FreeHeadLowering (bottom)
open UniformArrowOperand (calls)
open NormalHead (Develop)

/-- Extend a list of types indexed by term variables. -/
def extendTypes (p : Ty) (e : Nat → Ty) : Nat → Ty
  | 0 => p
  | i+1 => e i

/-- Extend under a fresh type variable and a parameter of that type. -/
def fresh (e : Nat → Ty) : Nat → Ty :=
  extendTypes (.var 0) (fun i => Ty.rename Nat.succ (e i))

/-- Only variables at bottom may be used as operators in the endpoint. -/
def Good (e : Nat → Ty) (w : Term) : Prop :=
  redexes w = 0 ∧ ∀ i, calls i w = true → e i = bottom

/-- The head of an application in a good endpoint. -/
def Head (e : Nat → Ty) : Term → Prop
  | .var i => e i = bottom
  | .app _ _ => True
  | .lam _ => False

/-- A neutral endpoint has a prescribed result. -/
def Result (e : Nat → Ty) : Term → Ty → Prop
  | .var i, p => p = e i
  | .app _ _, p => p = bottom
  | .lam _, _ => True

/-- Only the first parameter of a callable lambda needs a scheme. -/
def Scheme (e : Nat → Ty) (c : Term) (p : Ty) : Prop :=
  if calls 0 c then
    ∃ r, p = .arr bottom r ∧ Result (extendTypes bottom e) c r
  else
    ∃ r, p = .all .star (.arr (.var 0) r) ∧ Result (fresh e) c r

/-- Record whether the lambda was present before the second round. -/
def Fits (e : Nat → Ty) (m w : Term) (p : Ty) : Prop :=
  Result e w p ∧ ∀ b c, m = .lam b → w = .lam c → Scheme e c p

/-- Every used variable has a single declaration and a normal image.
The lambda condition in Fits is needed only at a newly exposed call. -/
def Env (d : List Kind) (g : List Ty) (e : Nat → Ty) (s : Nat → Term) (m : Term) : Prop :=
  ∀ i, 0 < occurrences i m → ∃ p w, g[i]? = some p ∧ F1.HasKind d p .star ∧
    Develop (s i) w ∧ redexes w = 0 ∧ Fits e (s i) w p

theorem dev_rename (h : Develop m w) (r : Nat → Nat) :
    Develop (rename r m) (rename r w) := by
  induction h generalizing r with
  | var => exact .var _
  | lam _ ih => exact .lam (ih _)
  | app _ _ l a => exact .app (l _) (a _)
  | @beta b B u U _ _ pos l a =>
    have eq : rename r (inst B U) = inst (rename (upRen r) B) (rename r U) := by
      simp only [inst, TermCandidates.rename_subst, TermCandidates.subst_rename]
      congr 1
      funext i
      cases i <;> rfl
    rw [eq]
    exact .beta (l _) (a _) (by rwa [RelevantSupport.occurrences_upRen])

theorem good_lam (h : Good e (.lam c)) : Good (extendTypes bottom e) c := by
  refine ⟨h.1,?_⟩
  rintro (_ | i) hit
  · rfl
  · exact h.2 i hit

theorem good_app (h : Good e (.app f u)) : Good e f ∧ Good e u ∧ Head e f := by
  have nf := h.1
  unfold redexes at nf
  refine ⟨⟨by omega,fun i yes => h.2 i (by simp [calls,yes])⟩,
          ⟨by omega,fun i yes => h.2 i (by simp [calls,yes])⟩,?_⟩
  cases f with
  | var i => exact h.2 i (by simp [calls])
  | app => trivial
  | lam b => change 1 + redexes (.lam b) + redexes u = 0 at nf; omega

end FrontierResearch.Lowering.RoundPairTyping
