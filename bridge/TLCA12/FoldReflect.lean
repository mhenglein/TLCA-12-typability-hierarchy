import TLCA12.FoldExpose
import TLCA12.FoldProgram

/-! Recover all the copied declarations at once. Only the finite
fibres need to be enumerated. The action and ambient kind context
are unchanged, even if the original graph is infinite. -/
namespace TLCA12.Offset.Fold.Layout
open FomegaCollapse Network Scheme

variable {X E V : Type} {G : Diagram V E X} {p : Layout G} {K : List Kind}
  {r : Nat} {D : Alphabet X} {S : Action D r K} {m : p.Cell → Tm}
  {A : V → Con K .star} {B : E → Con K .star}

theorem reflect (h : Realizes G (fun v => some (p.program m v)) S A B) :
    ∃ (T : p.Cell → Con K .star) (U : p.Pin → Con K .star),
      Realizes p.expand (fun c => some (m c)) S T U := by
  have splitAt (v : V) := (p.local_iff m v (Γ := (G.slots v).map B)
    (by simp)).mp (h.term v _ rfl)
  let U (v : V) := Classical.choose (splitAt v)
  let T (v : V) := Classical.choose (Classical.choose_spec (splitAt v))
  have pieces (v : V) :
      (∀ i, Ranked r ((G.slots v).map B) (p.readAt v i) (U v i)) ∧
      (∀ j, Ranked r (List.ofFn (U v)) (m ⟨v,j⟩) (T v j)) ∧
      Ranked r (List.ofFn (T v)) (pack (p.width v)) (A v) :=
    Classical.choose_spec (Classical.choose_spec (splitAt v))
  refine ⟨fun c => T c.1 c.2,fun e => U e.1 e.2,
    fun c => ((pieces c.1).2.1 c.2).fits,fun e => ((pieces e.1).1 e.2).fits,?_,?_⟩
  · rintro ⟨v,j⟩ t eq
    cases eq
    simpa only [expand,List.map_ofFn,Function.comp_def] using (pieces v).2.1 j
  · rintro ⟨v,i⟩
    have atI : ((G.slots v).map B)[p.slot v i]? = some (B (p.port v i)) := by
      simp [List.getElem?_map,p.get]
    have read := oneProjection atI ((pieces v).1 i)
    exact expose S _ _ (T (G.src (p.port v i))) (p.tag v i)
      (pieces _).2.2 (h.edge (p.port v i)) read

theorem backward (h : At D r G (fun v => some (p.program m v))) :
    At D r p.expand (fun c => some (m c)) := by
  obtain ⟨K,S,_,_,typed⟩ := h
  exact ⟨K,S,reflect typed⟩

end TLCA12.Offset.Fold.Layout
