import TLCA12.SpectrumTemplate
import TLCA12.SpectrumConsistent

/-! One substitution into a common typing, followed by conversion at
each of the two endpoints. A template does not depend on the actual
words. In particular prefix tags can be added before realization. -/
namespace TLCA12.Offset.Spectrum
open FomegaCollapse Scheme LiftSite Network

variable {V E X C J : Type} {D : Alphabet X} {r : Nat} {G : Diagram V E X}
  {m : Mark G C} {p : V → Option Tm} {K : List Kind} {es : List E}

theorem restore {A : V → Con K .star} {B : E → Con K .star} {f : C → KSub K []}
    (all : ∀ e, e ∈ es)
    (ff : ∀ c, KSub.Fits r (f c)) (ha : ∀ v, (A v).Fits r) (hb : ∀ e, (B e).Fits r)
    (term : ∀ v t, p v = some t → Ranked r ((G.slots v).map B) t (A v))
    (test : ∀ e, Ranked r [(A (G.src e)).sub (f (m.send e))] (.var 0)
      ((B e).sub (f (m.recv e))))
    (h : Interpolates D r (m.demands es) f) : At D r G p := by
  obtain ⟨W,S,g,hg,values⟩ := h
  have reads (u c) (mem : (u,c) ∈ m.demands es) (T : Con K .star) :
      (S.run u (T.sub g)).Conv ((T.sub (f c)).ren (fromEmpty W)) := by
    rw [← S.seq_eq,Con.sub_sub,Con.sub_ren]
    exact Con.sub_congr T (fun _ y => values u c mem y)
  have fa (v) := (ha v).sub hg
  have fb (e) := (hb e).sub hg
  refine ⟨W,S,fun v => (A v).sub g,fun e => (B e).sub g,fa,fb,?_,?_⟩
  · intro v t eq
    simpa only [List.map_map,Function.comp_def] using (term v t eq).sub _ hg
  · intro e
    have give : (G.give e,m.send e) ∈ m.demands es :=
      List.mem_flatMap.mpr ⟨e,all e,by simp⟩
    have take : (G.take e,m.recv e) ∈ m.demands es :=
      List.mem_flatMap.mpr ⟨e,all e,by simp⟩
    have use := Ranked.conv (.var (i := 0)
      (Γ := [S.run (G.give e) ((A (G.src e)).sub g)]) rfl (S.fit _ (fa _)))
      (reads _ _ give _) (((ha _).sub (ff _)).ren _)
    exact (changeInput use ((test e).ren (fromEmpty W))).conv
      (reads _ _ take _).symm (S.fit _ (fb _))

theorem tagged {t : Tags G J} : Template (t.code m) p r ↔ Template m p r := Iff.rfl

end TLCA12.Offset.Spectrum
