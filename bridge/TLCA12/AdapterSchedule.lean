import TLCA12.AdapterIncompatible

/-! Remove a common prefix to obtain a diagram satisfying the
commuting-word theorem. Prepend it to the resulting schedule. -/
namespace TLCA12.Offset.Adapter
open Network Scheme

variable {V E X : Type} [DecidableEq X] {G : Diagram V E X}
  {D : Alphabet X} {u v : List X}

theorem scheduled (h : Uniform G u v) (ok : Compatible D u v)
    (fin : FiniteGraph V) (ac : Acyclic G.d) : Schedulable D G := by
  obtain ⟨p,x,y,hu,hv,apart⟩ := factor ok
  have joint : Joint D (withWords G x y) :=
    ⟨fun _ _ => exchange apart,fun _ _ => Same.refl _⟩
  obtain ⟨s,aligned⟩ := possible (G := withWords G x y) fin ac joint
  refine ⟨fun w => p ++ s w,?_⟩
  intro w e he
  obtain ⟨a,b,left,right⟩ := aligned w e he
  change Same D (s w) (y ++ a) at left
  change Same D (x ++ a) (s (G.src e) ++ b) at right
  refine ⟨a,b,?_,?_⟩
  · rw [h.take]
    exact (left.pre p).trans (by simpa only [List.append_assoc] using (hv.post a).symm)
  · rw [h.give]
    apply (hu.post a).trans
    simpa only [List.append_assoc] using right.pre p

end TLCA12.Offset.Adapter
