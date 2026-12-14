import TLCA12.SpectrumExact
import TLCA12.SpectrumRestore

/-! The set of positive orders of a fixed labelling is unchanged on
scheduled, consistently colored sites. No acyclicity is required. -/
namespace TLCA12.Offset.Spectrum
open FomegaCollapse Scheme LiftSite Network

variable {V E X J C : Type} {D : Alphabet X} {r : Nat} {G : Diagram V E X}
  {m : Mark G C} {p : V → Option Tm} {t : Tags G J} [DecidableEq X]

theorem realizeAll (ports : FiniteGraph E) (ok : m.Matches D) (h : Template m p r) :
    At D r G p := by
  obtain ⟨K,A,B,f,b,hf,ha,hb,term,test⟩ := h
  obtain ⟨es,nd,all⟩ := ports
  apply restore (m := m) all hf ha hb term test
  apply (interpolation D (m.demands es) b hf).mpr
  intro u c hu v d hv cmp
  rw [ok es u c hu v d hv cmp]
  exact fun ⦃_⦄ _ => .refl _

theorem realize (ports : FiniteGraph E) (ok : t.Agrees m D) (h : Template m p r) :
    At D r G p := by
  classical
  exact Tags.strip t (realizeAll ports (Tags.markedMatches ok) (tagged.mpr h))

theorem back (ports : FiniteGraph E) (ok : t.Agrees m D)
    (h : At (letters C) r m.simple p) : At D r G p :=
  realize ports ok (closeLetters h)

/-- A single word per color permits the reverse implication at order
zero as well, even on sites with feedback. -/
theorem uniform_iff (ports : FiniteGraph E) (ok : t.Agrees m D)
    (w : C → List X) (send : ∀ e, G.give e = w (m.send e))
    (recv : ∀ e, G.take e = w (m.recv e)) :
    At D r G p ↔ At (letters C) r m.simple p :=
  ⟨fun h => letters_iff.mpr (uniform w send recv h),back ports ok⟩

variable [DecidableEq C]

theorem templates_iff (ports : FiniteGraph E) (colors : FiniteGraph C)
    (ok : t.Agrees m D) (plan : Schedulable D m.sites) (hr : 1 ≤ r) :
    At D r G p ↔ Template m p r :=
  ⟨extract colors plan hr,realize ports ok⟩

theorem spectrum (ports : FiniteGraph E) (colors : FiniteGraph C)
    (ok : t.Agrees m D) (plan : Schedulable D m.sites) (hr : 1 ≤ r) :
    At D r G p ↔ At (letters C) r m.simple p :=
  ⟨reduce colors plan hr,back ports ok⟩

end TLCA12.Offset.Spectrum
