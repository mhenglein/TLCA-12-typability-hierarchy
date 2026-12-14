import TLCA12.PairSplitSkip

/-! When vertices are finite, unused ports may be represented by one
port per supplier. Every port, including an unused one, still gets a link. -/
namespace TLCA12.Offset.PairSplit
open FomegaCollapse Scheme PairShape Network

variable {K : List Kind} {r : Nat} {s t : KSub K K}
  {X V E : Type} {G : Diagram V E X} {p : V → Option Tm}
  {A : V → Con K .star} {B : E → Con K .star}
  {P Q : Con K .star} {S : V → Prop} {v : V} {e : E} {i j n : Nat}

private theorem represent (G : Diagram V E X) (fin : FiniteGraph V ∨ FiniteGraph E) :
    ∃ (es : List E) (f : E → E), (∀ e, f e ∈ es) ∧ (∀ e, G.src (f e) = G.src e) ∧
      ∀ v e, e ∈ G.slots v → f e = e := by
  classical
  rcases fin with ⟨vs,_,all⟩|⟨es,_,all⟩
  · let used := vs.flatMap G.slots
    have pick (v) : ∃ xs : List E, ∀ e, G.src e = v → ∃ j ∈ xs, G.src j = v := by
      by_cases a : ∃ j, G.src j = v
      · obtain ⟨j,h⟩ := a
        exact ⟨[j],fun _ _ => ⟨j,List.mem_cons_self,h⟩⟩
      · exact ⟨[],fun e h => False.elim (a ⟨e,h⟩)⟩
    obtain ⟨xs,h⟩ := Classical.axiomOfChoice pick
    have each (e) : ∃ j, j ∈ used ++ vs.flatMap xs ∧ G.src j = G.src e ∧ (e ∈ used → j = e) := by
      by_cases m : e ∈ used
      · exact ⟨e,List.mem_append_left _ m,rfl,fun _ => rfl⟩
      · obtain ⟨j,g,eq⟩ := h _ e rfl
        exact ⟨j,List.mem_append_right _ (List.mem_flatMap.mpr ⟨_,all _,g⟩),eq,
          fun hm => False.elim (m hm)⟩
    obtain ⟨f,b⟩ := Classical.axiomOfChoice each
    exact ⟨_,f,fun e => (b e).1,fun e => (b e).2.1,
      fun v e m => (b e).2.2 (List.mem_flatMap.mpr ⟨v,all v,m⟩)⟩
  · exact ⟨es,id,all,fun _ => rfl,fun _ _ _ => rfl⟩

theorem restrictPorts (g : Common G p r s t A B) (fin : FiniteGraph V ∨ FiniteGraph E) :
    ∃ (es : List E) (f : E → E), (∀ e, f e ∈ es) ∧ (∀ e, G.src (f e) = G.src e) ∧
      Common G p r s t A (B ∘ f) := by
  obtain ⟨es,f,all,src,keep⟩ := represent G fin
  refine ⟨es,f,all,src,g.bounded,g.first,g.second,g.out,fun _ => g.input _,?_,?_⟩
  · intro v x hx
    rw [List.map_congr_left (f := B ∘ f) (g := B) (fun e m => congrArg B (keep v e m))]
    exact g.term v x hx
  · intro e
    have h := g.edge (f e)
    rw [src] at h
    exact h

end TLCA12.Offset.PairSplit
