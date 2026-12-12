import FrontierResearch.Lowering.BatchFull

namespace FrontierResearch.Lowering.NestSpec
open Problem5 Problem5.Omega Subject SingleRedex FixedOperator
open CriticalDemands (context)
open FreeHeadLowering (bottom)
open NormalHead (Develop)
open BatchSpec (Active Returns Once Limits unary fixed flexible mixed)
open Batch (Offers)
open UniformArrowOperand (calls)
open CriticalPositiveCall (declaration)

/-- A normal input and the normal result of its inner call. Both must
serve as inputs to the same normal body in one final parallel round. -/
structure Pair (b v u : Term) : Prop where
  normal : redexes v = 0
  inner : Develop (inst b v) u
  outer : BatchSpec.Ready b u

theorem Pair.first (h : Pair b v u) : BatchSpec.Ready b v :=
  ⟨h.normal,u,h.inner,h.outer.1⟩

/-- Only classify the inputs and results that actually occur in a pair. -/
def Seen (b v : Term) := ∃ u, Pair b v u ∨ Pair b u v

theorem Seen.ready (h : Seen b v) : BatchSpec.Ready b v := by
  obtain ⟨u,a|a⟩ := h
  · exact a.first
  · exact a.outer

theorem Pair.left (h : Pair b v u) : Seen b v := ⟨_,.inl h⟩
theorem Pair.right (h : Pair b v u) : Seen b u := ⟨_,.inr h⟩

/-- The head is typed once at p. The literal term uses that head twice. -/
def Twice (n : Nat) (p : Ty) (m : Term) :=
  ∀ {f : Term}, F1.HasType [] (p :: context n) f p →
    ∃ t, F1.HasType [] (p :: context n)
      (.app f (.app f (rename Nat.succ m))) t

/-- Apply the very same head k times. -/
def chain (f : Term) : Nat → Term → Term
  | 0, v => v
  | k+1, v => .app f (chain f k v)

/-- The type is fixed outside the quantifier over all positive depths. -/
def Iterates (n : Nat) (p : Ty) (m : Term) :=
  ∀ {f : Term}, F1.HasType [] (p :: context n) f p →
    ∀ k : Nat, ∃ t, F1.HasType [] (p :: context n)
      (chain f (k+1) (rename Nat.succ m)) t

theorem Iterates.twice (h : Iterates n p m) : Twice n p m :=
  fun fn => h fn 1

/-- Each case of the proof supplies its own predicate on admissible inputs.
One step returns another admissible input together with an actual typing. -/
theorem iterate (P : Term → Prop) (start : P m)
    (step : ∀ v, P v → P (.app f v) ∧ ∃ t, F1.HasType [] g (.app f v) t)
    (k : Nat) : ∃ t, F1.HasType [] g (chain f (k+1) m) t := by
  have ok : ∀ j, P (chain f j m) := by
    intro j
    induction j with
    | zero => exact start
    | succ j ih => exact (step _ ih).1
  exact (step _ (ok k)).2

theorem endomorphism (h : F1.HasType [] (context n) m q) :
    Iterates n (.arr q q) m := by
  intro f fn k
  refine iterate (fun v => F1.HasType [] (.arr q q :: context n) v q)
    (SubjectPreservation.typing_weaken_head h _) ?_ k
  intro v hv
  exact ⟨.app fn hv,_,.app fn hv⟩

/-- Only the input's typing obligations depend on its normal image. -/
def Solution (b : Term) :=
  ∃ p, (∀ n, freeWidth (.lam b) ≤ n → F1.HasType [] (context n) (.lam b) p) ∧
    ∀ {v u n m}, Pair b v u → Offers n m v → Iterates n p m

end FrontierResearch.Lowering.NestSpec
