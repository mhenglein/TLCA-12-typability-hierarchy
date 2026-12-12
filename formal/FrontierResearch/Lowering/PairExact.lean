import FrontierResearch.Lowering.PairFlexible

/-! The endpoint type without any extra result quantifier is a single
instance of the stronger two-round typing theorem. -/
namespace FrontierResearch.Lowering.PairExact
open Problem5 Problem5.Omega Subject SingleRedex FixedOperator NormalHead
open CriticalDemands (context)
open FreeHeadLowering (bottom)

private theorem at_bottom (w : Term) (e : Nat → Ty) :
    PairResult.code e bottom w = PairType.code e w := by
  induction w generalizing e with
  | var | app => rfl
  | lam c ih =>
    rw [PairType.code,PairResult.code]
    have eq : bottom.rename Nat.succ = bottom := rfl
    rw [eq,ih,ih]

theorem typing (first : Develop m n) (second : Develop n w) (nf : redexes w = 0)
    (width : freeWidth m ≤ k) : F1.HasType [] (context k) m (PairType.canonical w) := by
  have kb : F1.HasKind [] bottom .star := .all (.var rfl)
  have h := F1.HasType.inst (PairFlexible.typing first second nf width) kb
  change F1.HasType [] (context k) m
    (instantiate (PairResult.result (PairResult.raised (fun _ => bottom)) (.var 0) w) bottom) at h
  rw [← PairResult.specialize] at h
  unfold PairResult.result at h
  have slots : PairResult.slots (fun _ => bottom) bottom = (fun _ => bottom) := by
    funext i; simp [PairResult.slots]
  rw [slots,at_bottom] at h
  exact h

end FrontierResearch.Lowering.PairExact
