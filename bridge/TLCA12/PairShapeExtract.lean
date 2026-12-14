import TLCA12.PairShapeDetect

/-! Applying a common prefix at every vertex leaves the residual
substitutions at the ports. Trace equality suffices at both ends. -/
namespace TLCA12.Offset.PairShape
open FomegaCollapse Scheme LiftSite Network

variable {V E X : Type} {D : Alphabet X} {r : Nat} {G : Diagram V E X}
  {p : V → Option Tm} {a b w x y : List X}

def AnyPair (G : Diagram V E X) (p : V → Option Tm) (r : Nat) :=
  ∃ (K : List Kind) (s t : KSub K K), ∃ A B, Common G p r s t A B

theorem extract (same : Adapter.Uniform G a b)
    (ha : Same D a (w ++ x)) (hb : Same D b (w ++ y)) (h : At D r G p) :
    ∃ (K : List Kind) (S : Action D r K), ∃ A B, Common G p r (S.seq x) (S.seq y) A B := by
  obtain ⟨K,S,A,B,bound,g⟩ := trim h
  refine ⟨K,S,fun z => S.run w (A z),fun e => S.run w (B e),bound,S.bound _,S.bound _,
    fun z => S.fit w (g.out z), fun e => S.fit w (g.input e),?_,?_⟩
  · intro z t ht
    simpa only [List.map_map,Function.comp_def,Action.seq_eq] using
      (g.term z t ht).sub (S.seq w) (S.bound w)
  · intro e
    rw [S.seq_eq,S.seq_eq,← S.apply_append,← S.apply_append]
    have edge := g.edge e
    rw [same.give,same.take] at edge
    exact compare (S.fit _ (g.out _)) (S.fit _ (g.input e)) (S.fit _ (g.out _)) edge
      (S.congr ha.symm _) (S.congr hb.symm _)

theorem forget (same : Adapter.Uniform G a b) (h : At D r G p) : AnyPair G p r := by
  obtain ⟨K,S,A,B,ok⟩ := extract (w := []) (x := a) (y := b) same (.refl _) (.refl _) h
  exact ⟨K,S.seq a,S.seq b,A,B,ok⟩

theorem ordered (same : Adapter.Uniform G a b) (eq : Same D b (a ++ y)) (h : At D r G p) :
    One G p r := by
  obtain ⟨K,S,A,B,ok⟩ := extract (x := []) same
    (by rw [List.append_nil]; exact .refl _) eq h
  exact ⟨K,S.seq y,A,B,ok⟩

theorem compatible [DecidableEq X] (same : Adapter.Uniform G a b)
    (ok : Compatible D a b) (h : At D r G p) : Two G p r := by
  obtain ⟨w,x,y,ha,hb,ind⟩ := Scheme.factor ok
  obtain ⟨K,S,A,B,typed⟩ := extract same ha hb h
  exact ⟨K,S.seq x,S.seq y,A,B,typed,S.commute ind⟩

end TLCA12.Offset.PairShape
