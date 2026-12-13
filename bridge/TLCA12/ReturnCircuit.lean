import TLCA12.ReturnSlots

/-! Run a lap from the root definition through its relays. -/
namespace TLCA12.Offset.Return
open FomegaCollapse Network Scheme

variable {X V E : Type} {G : Diagram V E X} {r : Nat} {K : List Kind}
  {D : Alphabet X} {S : Action D r K} {A : V → Con K .star}
  {B : E → Con K .star} {b : Tm} {s t : List X} {es : List E}

private theorem snoc {e : E} {f g : E → List X} (h : Path D f g (es ++ [e]) s t) :
    ∃ m, Path D f g es s m ∧ Replace D (f e) (g e) m t := by
  induction es generalizing s with
  | nil =>
    obtain ⟨m,⟨w,hs,hm⟩,last⟩ := h
    exact ⟨s,Same.refl _,w,hs,(show Same D m t from last).symm.trans hm⟩
  | cons a es ih =>
    obtain ⟨m,step,tail⟩ := h
    obtain ⟨z,pre,end'⟩ := ih tail
    exact ⟨z,⟨m,step,pre⟩,end'⟩

namespace Selection
variable (p : Selection G)

inductive Segment : List E → V → Prop
  | start : Segment [p.edge p.c.root] p.c.root
  | next {v : V} {es : List E} : p.c.live v → v ≠ p.c.root →
      Segment es (p.c.parent v) → Segment (es ++ [p.edge v]) v

def Lap (es : List E) := p.Segment es (p.c.parent p.c.root)

theorem exists_lap : ∃ es, p.Lap es := by
  let P (v : V) := ∃ es, p.Segment es v
  exact p.c.propagate P ⟨_,.start⟩ (fun _ hv ne ⟨_,pre⟩ => ⟨_,.next hv ne pre⟩)
    _ (p.c.link _ p.c.start).2

variable [DecidableEq V] [DecidablePred p.c.live]

theorem transmit (h : Realizes G (fun v => some (p.program b v)) S A B)
    {v : V} (hv : p.c.live v) (move : Replace D (G.give (p.edge v)) (G.take (p.edge v)) s t) :
    Ranked r [S.run s (A (p.c.parent v))] (if v = p.c.root then b else .var 0) (S.run t (A v)) := by
  obtain ⟨w,hs,ht⟩ := move
  have link := act (h.edge (p.edge v)) S w
  rw [p.src v hv,← S.apply_append,← S.apply_append] at link
  have localBody := act (p.read h v hv) S t
  apply changeInput _ localBody
  apply changeInput _ (link.conv (S.congr ht _).symm (S.fit _ (h.input _)))
  exact .conv (.var rfl (S.fit _ (h.out _))) (S.congr hs _) (S.fit _ (h.out _))

theorem along (h : Realizes G (fun v => some (p.program b v)) S A B)
    {v : V} (seg : p.Segment es v) (move : Path D G.give G.take es s t) :
    Ranked r [S.run s (A (p.c.parent p.c.root))] b (S.run t (A v)) := by
  induction seg generalizing t with
  | start =>
    obtain ⟨m,⟨w,hs,hm⟩,end'⟩ := move
    have ht := (show Same D m t from end').symm.trans hm
    simpa using p.transmit h p.c.start (s := s) (t := t) ⟨w,hs,ht⟩
  | next hv ne _ ih =>
    obtain ⟨m,steps,last⟩ := snoc move
    have pass := p.transmit h hv last
    rw [ite_eq_right ne] at pass
    exact Circuit.transport pass (ih steps)

theorem arrow (lap : p.Lap es) (move : Path D G.give G.take es s t)
    (ok : At D r G (fun v => some (p.program b v))) :
    Arrow D r s t (.lam b) := by
  obtain ⟨K,S,A,B,h⟩ := ok
  exact ⟨K,S,A (p.c.parent p.c.root),h.out _,.lam (p.along h lap move) (S.fit _ (h.out _))⟩

end Selection
end TLCA12.Offset.Return
