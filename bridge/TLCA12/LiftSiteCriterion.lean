import TLCA12.LiftSiteReduction
import TLCA12.LiftSiteWalk
import TLCA12.LiftSiteSelect

/-! Exact order descent with overlapping endpoint words. A schedule
is required only on the source sites. Constancy on compatible words
is required only on the target endpoints. -/
namespace TLCA12.Offset.LiftSite.Mark
open FomegaCollapse Scheme Network Palette Faces

variable {V E X C : Type} {G : Diagram V E X} {D : Alphabet X}
  {m : Mark G C} {p : V → Option Tm} {i r : Nat}
  [DecidableEq C] [DecidableEq X]

theorem extract (fin : FiniteGraph V) (ports : FiniteGraph E) (colors : FiniteGraph C)
    (plan : Schedulable D m.sites) (ac : Acyclic m.sites.d) (h : At D i G p) :
    Templates m.code p :=
  Faces.extract fin ports colors ac (reduce colors plan h)

theorem templates_iff (fin : FiniteGraph V) (ports : FiniteGraph E) (colors : FiniteGraph C)
    (ok : m.Matches D) (plan : Schedulable D m.sites)
    (ac : Acyclic m.sites.d) (hr : 1 ≤ r) :
    At D r G p ↔ Templates m.code p :=
  ⟨extract fin ports colors plan ac,realize ports colors ok hr⟩

theorem simple_iff (fin : FiniteGraph V) (ports : FiniteGraph E) (colors : FiniteGraph C)
    (ok : m.Matches D) (plan : Schedulable D m.sites)
    (ac : Acyclic m.sites.d) (hr : 1 ≤ r) (hi : 1 ≤ i) :
    At D r G p ↔ At (letters C) i m.simple p :=
  (templates_iff fin ports colors ok plan ac hr).trans
    (Faces.templates_iff fin ports colors m.separate ac hi).symm

theorem lower (fin : FiniteGraph V) (ports : FiniteGraph E) (colors : FiniteGraph C)
    (ok : m.Matches D) (plan : Schedulable D m.sites)
    (ac : Acyclic m.sites.d) (hr : 1 ≤ r) :
    Lowers (fun i => At D i G) r := by
  rintro p ⟨i,h⟩
  exact realize ports colors ok hr (extract fin ports colors plan ac h)

theorem necessary (fin : FiniteGraph V) (ports : FiniteGraph E) (plan : Schedulable D m.sites)
    (down : NormalLowers (fun i => At D i G) r) : Acyclic m.sites.d :=
  Classical.byContradiction fun cyc =>
    LongPath.obstruct fin ports (unbounded plan cyc) (maximal D G) r down

theorem criterion (fin : FiniteGraph V) (ports : FiniteGraph E) (colors : FiniteGraph C)
    (ok : m.Matches D) (plan : Schedulable D m.sites) (hr : 1 ≤ r) :
    Lowers (fun i => At D i G) r ↔ Acyclic m.sites.d :=
  ⟨fun down => necessary fin ports plan (r := r) (fun t _ => down (fun v => some (t v))),
    fun ac => lower fin ports colors ok plan ac hr⟩

theorem normalCriterion (fin : FiniteGraph V) (ports : FiniteGraph E) (colors : FiniteGraph C)
    (ok : m.Matches D) (plan : Schedulable D m.sites) (hr : 1 ≤ r) :
    NormalLowers (fun i => At D i G) r ↔ Acyclic m.sites.d :=
  ⟨necessary fin ports plan, fun ac t _ => lower fin ports colors ok plan ac hr
    (fun v => some (t v))⟩

theorem bounded_iff (fin : FiniteGraph V) (ports : FiniteGraph E) (colors : FiniteGraph C)
    (ok : m.Matches D) (plan : Schedulable D m.sites) (hr : 1 ≤ r) :
    Lowers (fun i => At D i G) r ↔ ¬ LongPath.Long D G := by
  rw [criterion fin ports colors ok plan hr,long_iff fin colors (junctions ok) plan,
    Classical.not_not]

end TLCA12.Offset.LiftSite.Mark
