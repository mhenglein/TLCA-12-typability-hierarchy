import FrontierResearch.Lowering.RoundPair

/-! The endpoint assigns types to the complete leading sequence of
lambdas, including any that first appear in round two. -/
namespace FrontierResearch.Lowering.PairType
open Problem5 Problem5.Omega Subject SingleRedex FixedOperator
open FreeHeadLowering (bottom)
open UniformArrowOperand (calls)
open RoundPairTyping (fresh extendTypes Head)

/-- A called parameter needs ⊥. An uncalled one admits an arbitrary
type. Only the body of a leading lambda needs further inspection. -/
def code (e : Nat → Ty) : Term → Ty
  | .var i => e i
  | .app _ _ => bottom
  | .lam c =>
    if calls 0 c then .arr bottom (code (extendTypes bottom e) c)
    else .all .star (.arr (.var 0) (code (fresh e) c))

abbrev canonical := code (fun _ => bottom)

end FrontierResearch.Lowering.PairType
