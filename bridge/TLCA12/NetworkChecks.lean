import TLCA12.NetworkSpectrum

namespace TLCA12.Network.Checks
open FomegaCollapse

/-- The last client receives the output of b twice and that of c once. -/
inductive Port | a | b | c | out
  deriving DecidableEq

open Port

def diamond : Port → List Port
  | a => []
  | b | c => [a]
  | out => [b,c,b]

theorem diamondBound : Descends diamond 1 := by
  have plan : Plan diamond [] [a,b,c,out] := by simp [Plan,diamond]
  have all (v : Port) : v ∈ [a,b,c,out] := by cases v <;> simp
  intro p h
  obtain ⟨K,A,src⟩ := h
  obtain ⟨B,hb⟩ := compileOmega src plan
  obtain ⟨_,ht⟩ := closed_collapse hb
  exact ⟨_,decode plan all (ht.toRanked Target.singletonNames)⟩

theorem twoCycle (i : Nat) : Realizes (fun b : Bool => [!b]) (i+1) := by
  have h : ¬ Acyclic (fun b : Bool => [!b]) := by
    intro ac
    exact ac false ⟨1, .snoc (.snoc .nil (v := true) (by simp)) (by simp)⟩
  exact hierarchy h i

theorem loop (i : Nat) : Realizes (fun _ : Unit => [()]) (i+1) := by
  apply hierarchy
  intro ac
  exact ac () ⟨0,.snoc .nil (by simp)⟩

theorem empty {d : Empty → List Empty} {r : Nat} : Realizes d r ↔ r = 0 := by
  have fin : FiniteGraph Empty := ⟨[],.nil,fun v => nomatch v⟩
  have ac : Acyclic d := fun v => nomatch v
  have ed : Edgeless d := fun v => nomatch v
  simp [spectrum fin,ac,ed]

theorem oneEdge : Realizes (fun b : Bool => if b then [false] else []) 1 :=
  edge (u := false) (v := true) (by simp) (by decide)

end TLCA12.Network.Checks
