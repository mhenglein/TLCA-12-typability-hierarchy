import TLCA12.PairShapeExact
import TLCA12.WalkTestTransfer

/-! Witness the limit of path inclusion on every wiring with
unbounded incoming lengths at some vertex. Both assignments admit every route. -/
namespace TLCA12.Offset.WalkTest
open FomegaCollapse Scheme Return

variable {X V E : Type} {D : Alphabet X} {G : Diagram V E X}
  {s t : List X} {p : List E} {e : E} {v : V} {K : List Kind} {r : Nat}


open Adapter
variable {u : V} {b : List X}

private theorem unrestricted (D : Alphabet X) (G : Diagram V E X) (b : List X)
    (p : List E) (s : List X) :
    ∃ t, Path D (withWords G [] b).give (withWords G [] b).take p s t := by
  induction p generalizing s with
  | nil => exact ⟨s,.refl _⟩
  | cons e p ih =>
    obtain ⟨t,h⟩ := ih (b ++ s)
    exact ⟨t,b ++ s,⟨s,.refl _,.refl _⟩,h⟩

private theorem route {a : List X} (h : LongPath.Route (withWords G [] a) u p v) :
    LongPath.Route (withWords G [] b) u p v := by
  induction h with
  | nil => exact .nil _
  | cons look _ ih => exact .cons look ih

theorem sameWalks (D : Alphabet X) (G : Diagram V E X) (b c : List X) (p : List E) :
    feasible D (withWords G [] b) p ↔ feasible D (withWords G [] c) p := by
  suffices imp : ∀ b c, feasible D (withWords G [] b) p →
      feasible D (withWords G [] c) p from ⟨imp b c,imp c b⟩
  rintro d f ⟨u,v,s,t,r,_⟩
  obtain ⟨z,h⟩ := unrestricted D G f p s
  exact ⟨u,v,s,z,route (b := f) r,h⟩

theorem limit [DecidableEq X] (D : Alphabet X) (G : Diagram V E X)
    (bad : ¬ PairShape.Heights G.d) (x : X) :
    (∀ p, feasible D (withWords G [] [x]) p ↔ feasible D (withWords G [] []) p) ∧
    ∃ m : V → Tm, (∀ v, (m v).Normal ∧ (m v).nodes = 2) ∧
      (∀ i, At D i (withWords G [] [x]) (fun v => some (m v))) ∧
      (∀ j, ¬ At D j (withWords G [] []) (fun v => some (m v))) := by
  obtain ⟨m,n,_,yes⟩ := PairShape.universal_small G bad
  refine ⟨sameWalks D G [x] [],m,n,?_,?_⟩
  · intro i
    apply (yes _ D _ _ i).mpr
    rintro ⟨w,h⟩
    have ne := LongPath.same_length h
    simp at ne
  · exact fun j sol => (yes _ D _ _ j).mp sol ⟨[],.refl _⟩

end TLCA12.Offset.WalkTest
