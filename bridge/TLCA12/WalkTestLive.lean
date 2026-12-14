import TLCA12.WalkTestLast

/-! A reversed path determines which coordinate to read at each
step. Only positions and suppliers are needed to choose this path. -/
namespace TLCA12.Offset.WalkTest
open FomegaCollapse Scheme Return

variable {X V E : Type} {D : Alphabet X} {G : Diagram V E X}
  {s t : List X} {p : List E} {e : E} {v : V} {K : List Kind} {r : Nat}

open LongPath

def live (G : Diagram V E X) [DecidableEq E] (v : V) : List E → Bool
  | [] => true
  | e :: p => decide (e ∈ G.slots v) && live G (G.src e) p

private theorem split {u : V} (h : LongPath.Route G u (p ++ [e]) v) :
    e ∈ G.slots v ∧ LongPath.Route G u p (G.src e) := by
  induction p generalizing u with
  | nil =>
    cases h with
    | cons he tail =>
      cases tail
      exact ⟨he,.nil _⟩
  | cons a p ih =>
    cases h with
    | cons ha tail =>
      obtain ⟨he,path⟩ := ih tail
      exact ⟨he,.cons ha path⟩

theorem active [DecidableEq E] :
    live G v p ↔ ∃ u, LongPath.Route G u p.reverse v := by
  induction p generalizing v with
  | nil => exact ⟨fun _ => ⟨v,.nil v⟩,fun _ => rfl⟩
  | cons e p ih =>
    simp only [live,Bool.and_eq_true,decide_eq_true_eq,ih,List.reverse_cons]
    constructor
    · rintro ⟨he,u,path⟩
      exact ⟨u,path.append (.cons he (.nil _))⟩
    · rintro ⟨u,path⟩
      obtain ⟨he,r⟩ := split path
      exact ⟨he,u,r⟩

def feasible (D : Alphabet X) (G : Diagram V E X) (es : List E) :=
  ∃ u v s t, LongPath.Route G u es v ∧ Path D G.give G.take es s t

theorem feasible_iff [DecidableEq E] :
    feasible D G p.reverse ↔ ∃ v t, live G v p ∧ ends D G p t := by
  constructor
  · rintro ⟨u,v,s,t,path,run⟩
    exact ⟨v,t,active.mpr ⟨u,path⟩,s,run⟩
  · rintro ⟨v,t,h,s,run⟩
    obtain ⟨u,path⟩ := active.mp h
    exact ⟨u,v,s,t,path,run⟩

end TLCA12.Offset.WalkTest
