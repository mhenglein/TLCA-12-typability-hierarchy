import TLCA12.CyclicSync
import TLCA12.CyclicLength

/-! Realize the arithmetic justifications by words. A conflicting
giving word may reset the chosen output to empty. Its failure is
still tested on the original slot and no false dependency is used. -/
namespace TLCA12.Offset.Cyclic
open Network Scheme Dual

variable {V E X : Type} [DecidableEq X] {G : Diagram V E X} {a b : X}
  {l t : V → Nat} {s : V → List X}

def width (a b : X) (f : E → List X) (e : E) := (watch a b (f e)).length

private def Supported (a b : X) (G : Diagram V E X) (l t : V → Nat)
    (s : V → List X) (v : V) :=
  Grounded a b G s t v ∧
    ((∀ e ∈ G.slots v, Matches a b G s e) →
      (∀ u, t u < t v → (s u).length = l u) → (s v).length = l v)

private theorem pick (h : Stable G (width a b G.give) (width a b G.take) l t)
    (v : V) (prev : ∀ u, t u < t v → List X) :
    ∃ z : List X, ∀ s, s v = z → (∀ u (lt : t u < t v), s u = prev u lt) →
      Supported a b G l t s v := by
  classical
  rcases (h v).2 with empty|⟨e,he,eq,zero|lt⟩
  · exact ⟨[],fun _ p _ => ⟨.inl p,fun _ _ => by simp [p,empty]⟩⟩
  · exact ⟨watch a b (G.take e),fun _ p _ =>
      ⟨.inr ⟨e,he,.inl p⟩,fun _ _ => by rw [p,zero]; rfl⟩⟩
  by_cases good : Comparable (watch a b (G.give e)) (prev (G.src e) lt)
  · refine ⟨watch a b (G.take e) ++
      (prev (G.src e) lt).drop (width a b G.give e),?_⟩
    intro y val back
    have m : Matches a b G y e := by unfold Matches; rw [back _ lt]; exact good
    have p : y v = block a b G y e := by unfold block; rw [back _ lt]; exact val
    refine ⟨.inr ⟨e,he,.inr ⟨lt,m,p⟩⟩,?_⟩
    intro _ earlier
    rw [p,block,List.length_append,List.length_drop,earlier _ lt,eq]
    rfl
  · refine ⟨[],?_⟩
    intro y val back
    refine ⟨.inl val,fun ok _ => False.elim (good ?_)⟩
    rw [← back _ lt]
    exact ok _ he

private theorem choose (h : Stable G (width a b G.give) (width a b G.take) l t) :
    ∃ s, ∀ v, Supported a b G l t s v := by
  let select (v : V) (prev : ∀ u, t u < t v → List X) := Classical.choose (pick h v prev)
  let y := (measure t).wf.fix (C := fun _ => List X) select
  refine ⟨y,fun v => ?_⟩
  apply Classical.choose_spec (pick h v (fun u _ => y u)) y _ (fun _ _ => rfl)
  exact WellFounded.fix_eq (measure t).wf (C := fun _ => List X) select v

/-- Either we have a projected solution, or a locally conflicting
edge or pair with an acyclic explanation for each selected word. -/
theorem realize (h : Stable G (width a b G.give) (width a b G.take) l t) :
    ∃ s, (∀ v, Grounded a b G s t v) ∧
      (Solved a b G s t ∨ ∃ v, Conflict a b G s v) := by
  classical
  obtain ⟨y,hy⟩ := choose h
  refine ⟨y,fun v => (hy v).1,?_⟩
  by_cases bad : ∃ v, Conflict a b G y v
  · exact .inr bad
  have ok (v) (e) (he : e ∈ G.slots v) : Matches a b G y e :=
    Classical.byContradiction fun no => bad ⟨v,.inl ⟨e,he,no⟩⟩
  have lengths : ∀ u, (y u).length = l u := by
    intro u
    exact (measure t).wf.induction (C := fun v => (y v).length = l v) u
      (fun v ih => (hy v).2 (ok v) ih)
  refine .inl (fun v => ⟨(hy v).1,(Dual.ready ?_ (fun f => bad ⟨v,f⟩)).2⟩)
  have bound (e : E) (he : e ∈ G.slots v) :
      (block a b G y e).length ≤ (y v).length := by
    rw [block,List.length_append,List.length_drop,lengths,lengths]
    exact (h v).1 e he
  refine ⟨?_,fun e he _ => bound e he⟩
  rcases (hy v).1 with emp|⟨e,he,eq|⟨_,_,eq⟩⟩
  · exact .inl emp
  · refine .inr ⟨e,he,ok v e he,?_⟩
    have pre : y v <+: block a b G y e := by rw [eq,block]; exact List.prefix_append ..
    exact pre.eq_of_length_le (bound e he)
  · exact .inr ⟨e,he,ok v e he,eq⟩

end TLCA12.Offset.Cyclic
