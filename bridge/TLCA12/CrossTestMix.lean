import TLCA12.WalkTestBoundary

/-! Use a reversed copy of each port in p. Set the receiving word
of every unused reversed copy to the empty word to retain finite range. -/
namespace TLCA12.Offset.CrossTest
open FomegaCollapse Scheme Return WalkTest

variable {X V E : Type} {D : Alphabet X} {G : Diagram V E X}
  {s t : List X} {p : List E} {e : E} {v : V} {K : List Kind} {r : Nat}


variable [DecidableEq E] {q h : List E} {w : List (E ⊕ E)}

def mixed (G : Diagram V E X) (p : List E) : Diagram V (E ⊕ E) X :=
  ⟨fun _ => [],Sum.elim G.src G.src,Sum.elim G.give G.take,
    Sum.elim G.take (fun e => if e ∈ p then G.give e else [])⟩

theorem finite (fin : PairShape.Probe.FiniteInputs G) (p : List E) :
    PairShape.Probe.FiniteInputs (mixed G p) := by
  obtain ⟨ws,all⟩ := fin
  refine ⟨[] :: ws ++ p.map G.give,?_⟩
  rintro (e|e)
  · exact List.mem_append_left _ (List.mem_cons_of_mem _ (all e))
  · change (if e ∈ p then G.give e else []) ∈ _
    split
    · rename_i he
      exact List.mem_append_right _ (List.mem_map.mpr ⟨_,he,rfl⟩)
    · exact List.mem_append_left _ List.mem_cons_self

def forward (q : List E) : List (E ⊕ E) := q.map Sum.inl

def undo (h : List E) (w : List (E ⊕ E)) := h.reverse.map Sum.inr ++ w

theorem forward_iff :
    ends D (mixed G p) (forward q) t ↔ ends D G q t := by
  induction q generalizing t with
  | nil => rfl
  | cons e q ih =>
    rw [show forward (e::q) = .inl e :: forward q from rfl,WalkTest.extend,WalkTest.extend]
    simp only [ih]; rfl

theorem undo_iff (sub : ∀ e ∈ h, e ∈ p) :
    ends D (mixed G p) (undo h w) t ↔
      ∃ z, Path D G.give G.take h.reverse t z ∧ ends D (mixed G p) w z := by
  induction h generalizing w with
  | nil =>
    constructor
    · intro g
      exact ⟨_,Same.refl _,g⟩
    · rintro ⟨z,eq,g⟩
      exact changeEnd g (show Same D t z from eq).symm
  | cons e h ih =>
    have eq : undo (e::h) w = undo h (.inr e :: w) := by simp [undo]
    rw [eq,ih (fun a ha => sub a (List.mem_cons_of_mem _ ha)),List.reverse_cons]
    have step : (mixed G p).take (.inr e) = G.give e := ite_eq_left (sub e List.mem_cons_self)
    constructor
    · rintro ⟨z,first,rest⟩
      rw [WalkTest.extend,step] at rest
      obtain ⟨m,g,u,x,y⟩ := rest
      exact ⟨m,WalkTest.last.mpr ⟨z,first,u,y,x⟩,g⟩
    · rintro ⟨m,path,g⟩
      obtain ⟨z,first,u,y,x⟩ := WalkTest.last.mp path
      refine ⟨z,first,?_⟩
      rw [WalkTest.extend,step]
      exact ⟨m,g,u,x,y⟩

theorem intersection :
    (∃ t, ends D (mixed G p) (undo p (forward q)) t) ↔
      ∃ z, ends D G p z ∧ ends D G q z := by
  simp only [undo_iff (fun _ a => a),forward_iff]
  constructor
  · rintro ⟨t,z,h,g⟩
    exact ⟨z,⟨t,h⟩,g⟩
  · rintro ⟨z,⟨t,h⟩,g⟩
    exact ⟨t,z,h,g⟩

end TLCA12.Offset.CrossTest
