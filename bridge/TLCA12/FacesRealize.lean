import TLCA12.FacesRead

/-! Realizing finitely many closed substitutions uses the finite
proper-type selector. This direction is independent of acyclicity. -/
namespace TLCA12.Offset.Faces
open FomegaCollapse Network Palette Scheme

variable {V E X C Y : Type} {G : Diagram V E X} {p : V → Option Tm}
  {l : Codes G C} {D : Alphabet X} {r : Nat}

theorem realize [DecidableEq C] [DecidableEq X] (colors : FiniteGraph C)
    (sep : l.Separate D) (hr : 1 ≤ r) (h : Templates l p) : At D r G p := by
  obtain ⟨W,A,B,f,hf,ha,hb,term,test⟩ := h
  obtain ⟨cs,nd,all⟩ := colors
  obtain ⟨K,S,q,fit,sel⟩ := interpolateAt (D := D) cs nd l.word (fun c => projection cs c [])
    (fun ⦃_ _⦄ _ _ ne ok => ne (sep _ _ ok).symm)
    (fun c _ => (chooseFits c cs botFits).mono hr) (Nat.le_trans (low cs) hr)
  have pick (c) : q.sub (S.seq (l.word c)) = projection cs c K :=
    (sel c (all c)).trans (projectionRen c (fromEmpty K))
  let σ : KSub W K := mergeSub q f
  have hs : KSub.Fits r σ := mergeFits hr fit hf
  have chosen (c) (T : Con W .star) (ht : T.Fits 1) :
      (S.run (l.word c) (T.sub σ)).Conv ((T.sub (f c)).ren (fromEmpty K)) := by
    rw [← S.seq_eq]
    exact atChoice (all c) f (pick c) ht
  have fa (v) := ((ha v).mono hr).sub hs
  have fb (e) := ((hb e).mono hr).sub hs
  refine ⟨K,S,fun v => (A v).sub σ,fun e => (B e).sub σ,fa,fb,?_,?_⟩
  · intro v m hm
    simpa only [List.map_map,Function.comp_def] using ((term v m hm).mono hr).sub σ hs
  · intro e
    rw [l.give,l.take]
    have g := ((test e).mono hr).ren (fromEmpty K)
    have give := chosen (l.send e) _ (ha (G.src e))
    have take := chosen (l.recv e) _ (hb e)
    have use := Ranked.conv (.var (i := 0)
      (Γ := [S.run (l.word (l.send e)) ((A (G.src e)).sub σ)]) rfl (S.fit _ (fa _)))
      give ((((ha (G.src e)).sub (hf (l.send e))).mono hr).ren _)
    exact .conv (changeInput use g) take.symm (S.fit _ (fb e))

theorem template_change {f : C → List Y} (h : Templates l p) :
    Templates (l.newCodes f) p := h

end TLCA12.Offset.Faces
