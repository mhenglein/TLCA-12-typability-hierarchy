import TLCA12.ReturnHierarchy
import TLCA12.WalkNormalField

/-! Only active comparisons are needed. The body itself, with
a single input, may be typed after acting on both endpoints. -/
namespace TLCA12.Offset.Fold.Walk
open FomegaCollapse Network Scheme Return

variable {X V E : Type} {G : Diagram V E X} {D : Alphabet X} {r : Nat}
  {K : List Kind} {b : Tm} {s t : List X} {es : List E}

def body (c : Selection G) [DecidableEq V] (b : Tm) (v : V) :=
  if v = c.c.root then b else Tm.var 0

structure Route (c : Selection G) [DecidableEq V] (b : Tm)
    (S : Action D r K) (T : V → Con K .star) : Prop where
  fits : ∀ v, (T v).Fits r
  step : ∀ v, c.c.live v →
    Ranked r [S.run (G.give (c.edge v)) (T (c.c.parent v))] (body c b v)
      (S.run (G.take (c.edge v)) (T v))

variable {c : Selection G} [DecidableEq V] {S : Action D r K} {T : V → Con K .star}

theorem Route.move (h : Route c b S T) {v : V} (hv : c.c.live v)
    (step : Replace D (G.give (c.edge v)) (G.take (c.edge v)) s t) :
    Ranked r [S.run s (T (c.c.parent v))] (body c b v) (S.run t (T v)) := by
  obtain ⟨w,hs,ht⟩ := step
  have localStep := act (h.step v hv) S w
  rw [← S.apply_append,← S.apply_append] at localStep
  apply changeInput _ (localStep.conv (S.congr ht _).symm (S.fit _ (h.fits _)))
  exact .conv (.var rfl (S.fit _ (h.fits _))) (S.congr hs _) (S.fit _ (h.fits _))

private theorem lastStep {e : E} {f g : E → List X} (h : Path D f g (es ++ [e]) s t) :
    ∃ m, Path D f g es s m ∧ Replace D (f e) (g e) m t := by
  induction es generalizing s with
  | nil =>
    obtain ⟨m,⟨w,hs,hm⟩,last⟩ := h
    exact ⟨s,Same.refl _,w,hs,(show Same D m t from last).symm.trans hm⟩
  | cons a es ih =>
    obtain ⟨m,step,tail⟩ := h
    obtain ⟨z,pre,final⟩ := ih tail
    exact ⟨z,⟨m,step,pre⟩,final⟩

theorem Route.along (h : Route c b S T) {v : V} (seg : c.Segment es v)
    (move : Path D G.give G.take es s t) :
    Ranked r [S.run s (T (c.c.parent c.c.root))] b (S.run t (T v)) := by
  induction seg generalizing t with
  | start =>
    obtain ⟨m,⟨w,hs,hm⟩,last⟩ := move
    have ht := (show Same D m t from last).symm.trans hm
    simpa [body] using
      h.move c.c.start (s := s) (t := t) ⟨w,hs,ht⟩
  | next hv ne _ ih =>
    obtain ⟨m,steps,last⟩ := lastStep move
    have pass := h.move hv last
    rw [body,ite_eq_right ne] at pass
    exact Circuit.transport pass (ih steps)

theorem Route.arrow (h : Route c b S T) (lap : c.Lap es)
    (move : Path D G.give G.take es s t) : Arrow D r s t (.lam b) :=
  ⟨K,S,T (c.c.parent c.c.root),h.fits _,.lam (h.along lap move) (S.fit _ (h.fits _))⟩

end TLCA12.Offset.Fold.Walk
