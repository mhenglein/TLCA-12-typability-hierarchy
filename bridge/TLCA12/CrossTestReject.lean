import TLCA12.CrossTestCut

/-! The stored rows can share any number of final edges. Invert
only the last field of the final triple, without assumptions on its type. -/
namespace TLCA12.Offset.CrossTest
open FomegaCollapse Scheme Return WalkTest

variable {X V E : Type} {D : Alphabet X} {G : Diagram V E X}
  {s t : List X} {p : List E} {e : E} {v : V} {K : List Kind} {r : Nat}

variable {q h : List E} {w : List (E ⊕ E)} {f : E}

variable [DecidableEq E]

def Together (G : Diagram V E X) (p q : List E) := ∃ v, live G v p ∧ live G v q

theorem reject (atV : Together G p q) (sol : At D r G (terms G p q)) :
    ¬ ∃ t, ends D G p t ∧ ends D G q t := by
  classical
  rintro ⟨t,hp,hq⟩
  obtain ⟨v,lp,lq⟩ := atV
  obtain ⟨K,S,A,B,g⟩ := sol
  obtain ⟨σ,feed,main⟩ := simultaneous g (max p.length q.length) v t
  have l := leftRead feed (head p) (Nat.le_max_left ..) lp hp
  have x := rightRead feed (head q) (Nat.le_max_right ..) lq hq
  rw [pairTest,Cyclic.tripleCut] at main
  obtain ⟨L,Γ,T,z⟩ := Cyclic.lastField main
  rw [meet,ite_eq_left (Bool.and_eq_true_iff.mpr ⟨lp,lq⟩)] at z
  exact Fan.noLoop (Ranked.unrename (fun _ => Γ.length) ((Steps.ap l x).ranked z) (by simp))

end TLCA12.Offset.CrossTest
