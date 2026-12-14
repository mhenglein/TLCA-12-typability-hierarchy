import TLCA12.PairShapeProbeCriterion
import TLCA12.LongPathPeriod

/-! Internally store a walk with its last step first. The original
path relation reads ports in forward order. Keep incidence separate
from the set of attainable final words. -/
namespace TLCA12.Offset.WalkTest
open FomegaCollapse Scheme Return

variable {X V E : Type} {D : Alphabet X} {G : Diagram V E X}
  {s t : List X} {p : List E} {e : E} {v : V} {K : List Kind} {r : Nat}

def ends (D : Alphabet X) (G : Diagram V E X) (p : List E) (t : List X) :=
  ∃ s, Path D G.give G.take p.reverse s t

theorem last :
    Path D G.give G.take (p ++ [e]) s t ↔
      ∃ m, Path D G.give G.take p s m ∧ Replace D (G.give e) (G.take e) m t := by
  induction p generalizing s with
  | nil =>
    constructor
    · rintro ⟨m,⟨w,hs,hm⟩,end'⟩
      exact ⟨s,Same.refl _,w,hs,(show Same D m t from end').symm.trans hm⟩
    · rintro ⟨m,q,w,hm,ht⟩
      exact ⟨t,⟨w,(show Same D s m from q).trans hm,ht⟩,Same.refl _⟩
  | cons f p ih =>
    constructor
    · rintro ⟨z,first,rest⟩
      obtain ⟨m,h,end'⟩ := ih.mp rest
      exact ⟨m,⟨z,first,h⟩,end'⟩
    · rintro ⟨m,⟨z,first,h⟩,end'⟩
      exact ⟨z,first,ih.mpr ⟨m,h,end'⟩⟩

theorem extend :
    ends D G (e::p) t ↔ ∃ m, ends D G p m ∧ Replace D (G.give e) (G.take e) m t := by
  unfold ends
  rw [List.reverse_cons]
  constructor
  · rintro ⟨s,path⟩
    obtain ⟨m,first,step⟩ := last.mp path
    exact ⟨m,⟨s,first⟩,step⟩
  · rintro ⟨m,⟨s,path⟩,step⟩
    exact ⟨s,last.mpr ⟨m,path,step⟩⟩

theorem changeEnd (h : ends D G p s) (eq : Same D s t) : ends D G p t := by
  cases p with
  | nil => exact ⟨t,Same.refl _⟩
  | cons e p =>
    obtain ⟨m,first,w,x,y⟩ := extend.mp h
    exact extend.mpr ⟨m,first,w,x,eq.symm.trans y⟩

theorem derivative [DecidableEq X] :
    ends D G (e :: p) (G.take e ++ t) ↔ ends D G p (G.give e ++ t) := by
  constructor
  · intro h
    obtain ⟨m,prev,w,left,right⟩ := extend.mp h
    exact changeEnd prev (left.trans ((Return.cancel right).symm.pre _))
  · intro h
    exact extend.mpr ⟨_,h,t,.refl _,.refl _⟩

theorem principal [DecidableEq X] (h : ∃ s, ends D G p s) :
    ∃ w, ends D G p = Adapter.Divides D w := by
  obtain ⟨s,t,path⟩ := h
  obtain ⟨a,b,form⟩ := compress path
  refine ⟨b,?_⟩
  funext u
  apply propext
  constructor
  · rintro ⟨z,h⟩
    obtain ⟨w,_,g⟩ := (form z u).mp h
    exact ⟨w,g⟩
  · rintro ⟨w,g⟩
    exact ⟨a ++ w,(form _ _).mpr ⟨w,.refl _,g⟩⟩

end TLCA12.Offset.WalkTest
