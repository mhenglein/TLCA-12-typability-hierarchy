import TLCA12.SpectrumEdge

/-! Removing the order increase in the scheduled reduction, even if
the graph on sites has cycles. The result keeps the labelling. -/
namespace TLCA12.Offset.Spectrum
open FomegaCollapse Scheme Network LiftSite

variable {V E X C : Type} {G : Diagram V E X} {D : Alphabet X}
  {m : Mark G C} {p : V → Option Tm} {i : Nat}
  [DecidableEq C] [DecidableEq X]

theorem reduce (colors : FiniteGraph C) (plan : Schedulable D m.sites)
    (hi : 1 ≤ i) (h : At D i G p) : At (letters C) i m.simple p := by
  cases i with
  | zero => contradiction
  | succ r =>
    obtain ⟨s,hs⟩ := plan
    obtain ⟨K,S,A,B,b,t⟩ := trim h
    obtain ⟨L,⟨q⟩⟩ := copies b colors
    obtain ⟨cs,_,all⟩ := colors
    obtain ⟨T,ht⟩ := Classical.axiomOfChoice (Mark.input hs t)
    obtain ⟨f,hf⟩ := Classical.axiomOfChoice ht
    let u (v : V) (c : C) := s (v,c)
    refine ⟨names r cs K,Spectrum.action r cs K,
      fun v => pack q cs S (u v) (A v),fun e => pack q cs S (f e) (T e),
      fun v => fitPack q cs S _ (t.out v),fun e => fitPack q cs S _ (hf e).1,?_,?_⟩
    · intro v a ha
      exact term q cs S (fun e => (hf e).1) (fun e mem => (hf e).2.1 v mem)
        (t.term v a ha)
    · intro e
      obtain ⟨z,use⟩ := (hf e).2.2
      exact edge q cs S (all (m.send e)) (all (m.recv e))
        (t.out (G.src e)) (hf e).1 use

end TLCA12.Offset.Spectrum
