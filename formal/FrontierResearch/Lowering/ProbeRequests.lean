import FrontierResearch.Lowering.ProbePrefixes

/-! Matching requests allow independent payloads under both internal
prefixes. Bound variables in the two copies of r need not be unused. -/
namespace FrontierResearch.Lowering.ProbeRequests
open Problem5 Problem5.Omega OpenObservations

def row (r : List Kind) (a b c d : Ty) :=
  Ty.arr (quantify r (.arr (quantify r (.arr a b)) c)) d

inductive Request (r : List Kind) : List Kind → Ty → Prop where
  | arrow : F1.FirstContext r → F1.HasKind (r ++ (r ++ e)) a .star →
      F1.HasKind (r ++ (r ++ e)) b .star → F1.HasKind (r ++ e) c .star →
      F1.HasKind e d .star → Request r e (row r a b c d)
  | all : [F1.FirstKind k] → Request r (k :: e) t → Request r e (.all k t)
  | conv : Request r e t → F1.Conv e .star t u → Request r e u

end FrontierResearch.Lowering.ProbeRequests
