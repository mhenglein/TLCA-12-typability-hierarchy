import TLCA12.FoldReflect

/-! The compilation is exact for ordinary declarations. When the
action is idle each recovered variable judgement can be used by
ordinary substitution in the corresponding body. -/
namespace TLCA12.Offset.Fold
open FomegaCollapse Network Scheme
variable {X E V : Type} {G : Diagram V E X} {p : Layout G} {K : List Kind}
  {r : Nat} {D : Alphabet X} {m : p.Cell → Tm}
  {A : V → Con K .star} {B : E → Con K .star} {q : V → Option Tm}

theorem idle_iff :
    (∃ (A : V → Con K .star) (B : E → Con K .star),
      Realizes G q (.idle D r K) A B) ↔
    ∃ A : V → Con K .star, ∀ v, Node r G.d q A v := by
  constructor
  · rintro ⟨A,B,h⟩
    refine ⟨A,fun v => ⟨h.out v,fun t ht => ?_⟩⟩
    rw [← Tm.sub_id t]
    apply (h.term v _ ht).cut
    intro i Y getY _
    rw [List.getElem?_map] at getY
    obtain ⟨e,he,rfl⟩ := Option.map_eq_some_iff.mp getY
    have edge := h.edge e
    simp only [Action.idle_run] at edge
    apply edge.rename (fun _ => i)
    intro j T hj
    cases j with
    | zero => simpa [Diagram.d,he] using hj
    | succ j => simp at hj
  · rintro ⟨A,h⟩
    refine ⟨A,fun e => A (G.src e),fun v => (h v).1,fun e => (h _).1,?_,?_⟩
    · intro v t eq
      simpa only [Diagram.d,List.map_map,Function.comp_def] using (h v).2 t eq
    · intro e
      simp only [Action.idle_run]
      exact .var rfl (h _).1

theorem Layout.exact_order :
    AtOrder r G.d (fun v => some (p.program m v)) ↔
    AtOrder r p.expand.d (fun c => some (m c)) := by
  refine ⟨?_,Layout.forward⟩
  rintro ⟨K,h⟩
  let D : Alphabet X := ⟨fun _ _ => True,fun _ => trivial,fun _ => trivial⟩
  obtain ⟨A,B,l⟩ := (idle_iff (G := G) (D := D)).mpr h
  exact ⟨K,(idle_iff (G := p.expand) (D := D)).mp (Layout.reflect l)⟩

end TLCA12.Offset.Fold
