import TLCA12.PairShapeCriterion

/-! Inclusion between the four conditions. -/
namespace TLCA12.Offset.PairShape
open FomegaCollapse Scheme LiftSite Network

open Adapter

variable {V E X : Type} {r : Nat} {G : Diagram V E X} {p : V → Option Tm}

theorem One.two (h : One G p r) : Two G p r := by
  obtain ⟨K,t,A,B,h⟩ := h
  refine ⟨K,KSub.identity,t,A,B,h,?_⟩
  intro T
  simp only [Con.sub_id]
  exact .refl _

theorem Two.any (h : Two G p r) : AnyPair G p r := by
  obtain ⟨K,s,t,A,B,g,_⟩ := h
  exact ⟨K,s,t,A,B,g⟩

theorem ordinary (h : AtOrder r G.d p) : One G p r := by
  let H : Diagram V E Unit := ⟨G.slots,G.src,fun _ => [],fun _ => []⟩
  have same : Uniform H [] [] := ⟨fun _ => rfl,fun _ => rfl⟩
  have e : One H p r := ordered same (D := letters Unit) (y := []) (.refl _)
    (Offset.free _ h)
  obtain ⟨K,t,A,B,g⟩ := e
  exact ⟨K,t,A,B,g.bounded,g.first,g.second,g.out,g.input,g.term,g.edge⟩

variable [DecidableEq X] {D : Alphabet X} {a b : List X}

theorem fromOne (same : Uniform G a b) (left : ¬ Divides D b a)
    (h : One G p r) : At D r G p := by
  by_cases right : Divides D a b
  · exact (one_iff same right left).mpr h
  by_cases ok : Compatible D a b
  · exact (two_iff same ok left right).mpr h.two
  exact (any_iff same ok).mpr h.two.any

end TLCA12.Offset.PairShape
