import TLCA12.LiftSitePort
import TLCA12.LiftSiteTerm
import TLCA12.LiftSiteEdge

/-! Replace all comparisons by single color letters. One extra
constructor order suffices, including on cyclic diagrams. -/
namespace TLCA12.Offset.LiftSite.Mark
open FomegaCollapse Scheme Network

variable {V E X C : Type} {G : Diagram V E X} {D : Alphabet X}
  {m : Mark G C} {p : V → Option Tm} {i : Nat}
  [DecidableEq C] [DecidableEq X]

theorem reduce (colors : FiniteGraph C) (ok : Schedulable D m.sites) (h : At D i G p) :
    At (letters C) (i+1) m.simple p := by
  obtain ⟨s,hs⟩ := ok
  obtain ⟨K,S,A,B,b,t⟩ := trim h
  obtain ⟨L,⟨q⟩⟩ := copies b colors
  obtain ⟨cs,_,all⟩ := colors
  obtain ⟨T,ht⟩ := Classical.axiomOfChoice (input hs t)
  obtain ⟨f,hf⟩ := Classical.axiomOfChoice ht
  let u (v : V) (c : C) := s (v,c)
  refine ⟨selectors cs K,action cs b,
    fun v => q.pack cs S (u v) (A v),fun e => q.pack cs S (f e) (T e),
    fun v => q.fitPack cs S b _ (t.out v),fun e => q.fitPack cs S b _ (hf e).1,?_,?_⟩
  · intro v a ha
    exact q.term cs S b (fun e => (hf e).1) (fun e mem => (hf e).2.1 v mem)
      (t.term v a ha)
  · intro e
    obtain ⟨z,use⟩ := (hf e).2.2
    exact q.edge cs S b (all (m.send e)) (all (m.recv e))
      (t.out (G.src e)) (hf e).1 use

end TLCA12.Offset.LiftSite.Mark
