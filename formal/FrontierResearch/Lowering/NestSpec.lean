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

/-- Only the input's typing obligations depend on its normal image. -/
def Solution (b : Term) :=
  ∃ p, (∀ n, freeWidth (.lam b) ≤ n → F1.HasType [] (context n) (.lam b) p) ∧
    ∀ {v u n m}, Pair b v u → Offers n m v → Twice n p m

end FrontierResearch.Lowering.NestSpec
