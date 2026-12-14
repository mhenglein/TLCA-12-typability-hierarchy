import TLCA12.SpectrumRow

/-! In the packing construction the parameters are bounded by r+1.
The partial selector acts directly below that bound and pointwise
only while the residual kind still has order r+1. -/
namespace TLCA12.Offset.Spectrum
open FomegaCollapse Scheme LiftSite Palette

variable {K L : List Kind} {r : Nat} {X C : Type} {D : Alphabet X}
  (p : Copies (r+1) C K L) (cs : List C) (S : Action D (r+1) K)

def mix (u : C → List X) : KSub K (L ++ names r cs K) :=
  fun ⦃j⦄ x =>
    Stop.blend cs (find r j).2 ((Con.var (index r cs x)).ren (outerRen L _))
      (fun c => ((S.seq (u c) x).ren (p.put c)).ren (localRen L _))

def pack (u : C → List X) (A : Con K .star) : Con (names r cs K) .star :=
  bind _ L (A.sub (mix p cs S u))

theorem fitMix (u : C → List X) : KSub.Fits (r+1) (mix p cs S u) := by
  intro j x h
  exact (find r j).2.fit (Con.Fits.ren (a := Con.var (index r cs x)) (small r cs j) _)
    (fun c => ((S.bound (u c) x h).ren _).ren _) h

theorem fitPack (u : C → List X) {A : Con K .star} (h : A.Fits (r+1)) :
    (pack p cs S u A).Fits (r+1) :=
  bindFits p.bounded (h.sub (fitMix p cs S u))

theorem pick [DecidableEq C] {c : C} (hc : c ∈ cs) (u : C → List X)
    {A : Con K .star} (h : A.Fits (r+1)) :
    ((Spectrum.action r cs K).run [c] (pack p cs S u A)).Conv
      ((close ((S.run (u c) A).ren (p.put c))).ren (fromEmpty _)) := by
  unfold pack
  simp only [Action.run]
  apply specialize
  rw [← S.seq_eq,Con.sub_sub,Con.sub_ren,Con.sub_ren]
  apply properSub h
  intro j x _
  simp only [mix,Stop.sub,outerSub,localSub,Con.sub,Spectrum.action,read]
  rw [Con.ren_eq_sub (Choice.projection ..),Stop.projSub]
  exact (find r j).2.select hc (fun d => ((S.seq (u d) x).ren (p.put d)).ren (localRen L _))

end TLCA12.Offset.Spectrum
