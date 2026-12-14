import TLCA12.SpectrumConsistent
import TLCA12.SpectrumCombine

/-! Exact interpolation of simultaneous closed substitutions, including
at order zero. At higher kinds we test actual beta conversion of
constructor images, without eta. -/
namespace TLCA12.Offset.Spectrum
open FomegaCollapse Scheme LiftSite

variable {X C : Type} {K : List Kind} {r : Nat}
  {D : Alphabet X} {ts : List (List X × C)} {f : C → KSub K []}
  [DecidableEq X]

theorem literal (b : Bounded r K) (hf : ∀ c, KSub.Fits r (f c))
    (same : ∀ u c, (u,c) ∈ ts → ∀ v d, (v,d) ∈ ts → Compatible D u v → f c = f d) :
    ∃ (W : List Kind) (S : Action D r W) (g : KSub K W), KSub.Fits r g ∧
      ∀ u c, (u,c) ∈ ts → ∀ ⦃j⦄ (x : KVar K j), (g x).sub (S.seq u) = (f c x).ren (fromEmpty W) := by
  apply combine (R := fun u c => (u,c) ∈ ts) b
  intro j x
  have low := LiftSite.bound b x
  apply single low (fun c => hf c x low)
  intro u c p v d q h
  rw [same u c p v d q h]

theorem interpolation (D : Alphabet X) (ts : List (List X × C))
    (b : Bounded r K) (hf : ∀ c, KSub.Fits r (f c)) :
    Interpolates D r ts f ↔ Agrees D ts f := by
  refine ⟨necessary,?_⟩
  intro ok
  obtain ⟨p,eq,reset⟩ := representatives f
  have same : ∀ u c, (u,c) ∈ ts → ∀ v d, (v,d) ∈ ts → Compatible D u v →
      f (p c) = f (p d) := by
    intro u c a v d z h
    rw [reset c d (ok u c a v d z h)]
  obtain ⟨W,S,g,fit,read⟩ := literal (f := fun c => f (p c)) b (fun c => hf (p c)) same
  refine ⟨W,S,g,fit,?_⟩
  intro u c mem j x
  rw [read u c mem x]
  exact (eq c x).ren _

end TLCA12.Offset.Spectrum
