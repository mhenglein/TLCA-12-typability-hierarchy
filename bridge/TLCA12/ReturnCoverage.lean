import TLCA12.ReturnHierarchy

/-! Two older sufficient conditions imply repeatable feedback on
a cyclic graph. Neither condition is required for our test. -/
namespace TLCA12.Offset.Return
open Network Scheme

variable {X V E : Type} {G : Diagram V E X} {D : Alphabet X}
  {s t : List X} {f g : E → List X} {es : List E} {z : V → List X}

theorem select (cyc : ¬ Acyclic G.d) : Nonempty (Selection G) := by
  classical
  obtain ⟨c⟩ := circuit cyc
  have input (v) (hv : c.live v) :
      ∃ e, e ∈ G.slots v ∧ G.src e = c.parent v :=
    List.mem_map.mp (c.link v hv).1
  have choose (v) : ∃ e, c.live v → e ∈ G.slots v ∧ G.src e = c.parent v := by
    by_cases hv : c.live v
    · obtain ⟨e,h⟩ := input v hv
      exact ⟨e,fun _ => h⟩
    · obtain ⟨e,_⟩ := input _ c.start
      exact ⟨e,fun h => False.elim (hv h)⟩
  obtain ⟨e,h⟩ := Classical.axiomOfChoice choose
  refine ⟨c,e,fun v => (G.slots v).idxOf (e v),?_,fun v hv => (h v hv).2⟩
  intro v hv
  have lt := List.idxOf_lt_length_iff.mpr (h v hv).1
  exact (List.getElem?_eq_getElem lt).trans (congrArg some (List.getElem_idxOf lt))

private theorem pathPost (h : Path D f g es s t) (x : List X) :
    Path D f g es (s ++ x) (t ++ x) := by
  induction es generalizing s with
  | nil => exact (show Same D s t from h).post x
  | cons e es ih =>
    obtain ⟨m,⟨w,hs,hm⟩,tail⟩ := h
    exact ⟨m ++ x,⟨w ++ x,by simpa using hs.post x,by simpa using hm.post x⟩,ih tail⟩

private theorem beginAt (h : Path D f g es s t) {u : List X} (eq : Same D u s) :
    Path D f g es u t := by
  cases es with
  | nil => exact eq.trans h
  | cons e es =>
    obtain ⟨m,⟨w,hs,hm⟩,tail⟩ := h
    exact ⟨m,⟨w,eq.trans hs,hm⟩,tail⟩

private theorem crossPath (cross : Cross D G) (es : List E) :
    ∃ s t, Product G.give s ∧ Product G.take t ∧ Path D G.give G.take es s t := by
  induction es with
  | nil => exact ⟨[],[],.nil,.nil,Same.refl _⟩
  | cons e es ih =>
    obtain ⟨s,t,left,right,run⟩ := ih
    refine ⟨G.give e ++ s,t ++ G.take e,.cat (.one _) left,.cat right (.one _),
      G.take e ++ s,⟨s,.refl _,.refl _⟩,?_⟩
    exact beginAt (pathPost run _) (Product.swap cross left (.one e)).flip

theorem of_cross [DecidableEq X] (cyc : ¬ Acyclic G.d) (cross : Cross D G) :
    Feedback D G := by
  obtain ⟨p⟩ := select cyc
  obtain ⟨es,h⟩ := p.exists_lap
  obtain ⟨s,t,l,r,run⟩ := crossPath cross es
  exact ⟨p,es,h,compatible_path_iff.mp ⟨s,t,run,overlap (Product.swap cross l r)⟩⟩

private theorem extendEnd {m : List X} {e : E} (path : Path D f g es s m)
    (step : Replace D (f e) (g e) m t) : Path D f g (es ++ [e]) s t := by
  induction es generalizing s with
  | nil =>
    obtain ⟨w,l,r⟩ := step
    exact ⟨t,⟨w,(show Same D s m from path).trans l,r⟩,Same.refl _⟩
  | cons a es ih =>
    obtain ⟨u,first,next⟩ := path
    exact ⟨u,first,ih next⟩

private theorem scheduledPath (p : Selection G) (ok : ∀ v, Aligned D G z v)
    {v : V} (seg : p.Segment es v) :
    ∃ q, Path D G.give G.take es (z (p.c.parent p.c.root) ++ q) (z v) := by
  have step (u : V) (hu : p.c.live u) :
      ∃ q, Replace D (G.give (p.edge u)) (G.take (p.edge u))
        (z (p.c.parent u) ++ q) (z u) := by
    obtain ⟨w,q,a,b⟩ := ok u _ (List.mem_of_getElem? (p.get u hu))
    rw [p.src u hu] at b
    exact ⟨q,w,b.symm,a⟩
  induction seg with
  | start =>
    obtain ⟨q,first⟩ := step _ p.c.start
    exact ⟨q,_,first,Same.refl _⟩
  | next hv _ _ ih =>
    obtain ⟨q,path⟩ := ih
    obtain ⟨w,last⟩ := step _ hv
    exact ⟨q ++ w,by simpa using extendEnd (pathPost path w) last⟩

theorem of_schedule [DecidableEq X] (cyc : ¬ Acyclic G.d) (ok : Schedulable D G) :
    Feedback D G := by
  obtain ⟨p⟩ := select cyc
  obtain ⟨es,h⟩ := p.exists_lap
  obtain ⟨z,hz⟩ := ok
  obtain ⟨q,run⟩ := scheduledPath p hz h
  refine ⟨p,es,h,compatible_path_iff.mp ⟨_,_,run,?_⟩⟩
  intro a b _
  right
  exact ⟨watch a b q,by simp [watch]⟩

end TLCA12.Offset.Return
