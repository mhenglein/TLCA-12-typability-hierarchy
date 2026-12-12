import FrontierResearch.Lowering.Mix

/-! The extra application f f uses two occurrences of the very same
head. The mixed obligations for ordinary external inputs are unchanged. -/
namespace FrontierResearch.Lowering.SelfSpec
open Problem5 Problem5.Omega Subject SingleRedex FixedOperator
open CriticalDemands (context)
open BatchSpec (Ready Serves)
open Batch (Offers)
open NestSpec (Pair Iterates)
open NestDepth (Neutral)

def AcceptsSelf (p : Ty) :=
  ∀ {g f}, F1.HasType [] g f p → ∃ t, F1.HasType [] g (.app f f) t

/-- Reusing f as its own seed remains typable at every depth. -/
def Repeats (p : Ty) :=
  ∀ {g f}, F1.HasType [] g f p → ∀ k, ∃ t, F1.HasType [] g (NestSpec.chain f (k+1) f) t

theorem Repeats.once (h : Repeats p) : AcceptsSelf p := fun fn => h fn 0

def Solved (b : Term) :=
  ∃ p, F1.HasType [] (context (freeWidth (.lam b))) (.lam b) p ∧ Repeats p ∧
    (∀ {v n m}, Ready b v → Offers n m v → Serves n p m) ∧
    (∀ {v u n m}, Pair b v u → (Neutral b → Neutral u) → Offers n m v → Iterates n p m)

end FrontierResearch.Lowering.SelfSpec
