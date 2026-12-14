import TLCA12.WalkTestStates

/-! Only the receiving words must have finite range. For each prefix p
the sending words choose among the finitely many derivatives of L(p). -/
namespace TLCA12.Offset.WalkTest
open FomegaCollapse Scheme Return

variable {X V E : Type} {D : Alphabet X} {G : Diagram V E X}
  {s t : List X} {p : List E} {e : E} {v : V} {K : List Kind} {r : Nat}


open PairShape.Probe

def after (D : Alphabet X) (b : List X) (L : List X → Prop) (t : List X) :=
  ∃ w, Same D t (b ++ w) ∧ L w

theorem after_eq (D : Alphabet X) (G : Diagram V E X) (e : E) (p : List E) :
    ends D G (e::p) = after D (G.take e) (reach D G p (G.give e)) := by
  funext t
  apply propext
  rw [extend]
  constructor
  · rintro ⟨m,h,w,hg,ht⟩
    exact ⟨w,ht,changeEnd h hg⟩
  · rintro ⟨w,ht,h⟩
    exact ⟨_,h,w,Same.refl _,ht⟩

theorem representatives [DecidableEq X] (D : Alphabet X) (G : Diagram V E X)
    (ps : List (List E)) (fin : FiniteInputs G) :
    ∃ xs : List (List E), ∀ p ∈ ps, ∀ e, ∃ q ∈ xs, ends D G (e::p) = ends D G q := by
  classical
  obtain ⟨ws,all⟩ := fin
  obtain ⟨f,h⟩ := Classical.axiomOfChoice (listOne D G)
  let ls := ws.flatMap (fun b => (ps.flatMap f).map (after D b))
  let P (L : List X → Prop) := ∃ q, L = ends D G q
  let keep := ls.filter (fun L => decide (P L))
  have good (L : {L // L ∈ keep}) : P L.val :=
    of_decide_eq_true (List.mem_filter.mp L.property).2
  refine ⟨keep.attach.map (fun L => (good L).choose),?_⟩
  intro p hp e
  have mem : ends D G (e::p) ∈ keep := by
    apply List.mem_filter.mpr
    refine ⟨?_,decide_eq_true (show P _ from ⟨_,rfl⟩)⟩
    rw [after_eq]
    exact List.mem_flatMap.mpr ⟨_,all e,List.mem_map.mpr
      ⟨_,List.mem_flatMap.mpr ⟨_,hp,h p _⟩,rfl⟩⟩
  let L := (⟨_,mem⟩ : {L // L ∈ keep})
  exact ⟨_,List.mem_map.mpr ⟨L,List.mem_attach _ _,rfl⟩,(good L).choose_spec⟩

end TLCA12.Offset.WalkTest
