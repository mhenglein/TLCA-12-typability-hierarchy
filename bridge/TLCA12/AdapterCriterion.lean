import TLCA12.AdapterCopy
import TLCA12.AdapterSharing
import TLCA12.AdapterCompatible
import TLCA12.AdapterSchedule

/-! Exact classification of order descent with the variable tests
retained, for all finite diagrams with one common word pair. -/
namespace TLCA12.Offset.Adapter
open FomegaCollapse Network Scheme Return Fold

variable {V E X : Type} [DecidableEq X] {G : Diagram V E X} {D : Alphabet X}
  {u v : List X} {r : Nat}

def Success (D : Alphabet X) (G : Diagram V E X) :=
  ∃ w : Tour G, Twice D G.give G.take w.ports

theorem successful (same : Uniform G u v) (ok : Compatible D u v)
    (cyc : ¬ Acyclic G.d) : Success D G :=
  (Layout.feedback_iff D G).mp
    ⟨single G,feedback same.singleCopy ok (liftCycle cyc)⟩

theorem hierarchy (same : Uniform G u v) (ok : Compatible D u v)
    (cyc : ¬ Acyclic G.d) (j : Nat) :
    ∃ t : V → Tm, (∀ w, (t w).Normal) ∧ Threshold D G j t := by
  obtain ⟨w,run⟩ := successful same ok cyc
  exact Fold.Walk.hierarchy w run j

theorem lower (fin : FiniteGraph V) (ports : FiniteGraph E) (same : Uniform G u v)
    (hr : 1 ≤ r) (good : Acyclic G.d ∨ ¬ Compatible D u v) :
    Lowers (fun i => At D i G) r := by
  by_cases ok : Compatible D u v
  · have ac := good.resolve_right (fun bad => bad ok)
    rintro p ⟨i,h⟩
    have src := (Offset.iff_order (scheduled same ok fin ac)).mp h
    exact free D ((Network.classification fin hr).mpr ac p src.omega)
  · exact incompatible fin ports same ok hr

theorem necessary (same : Uniform G u v)
    (h : NormalLowers (fun i => At D i G) r) : Acyclic G.d ∨ ¬ Compatible D u v := by
  by_cases ac : Acyclic G.d
  · exact Or.inl ac
  · exact Or.inr (fun ok => Return.obstruct (maximal D G) (feedback same ok ac) h)

theorem criterion (fin : FiniteGraph V) (ports : FiniteGraph E) (same : Uniform G u v)
    (hr : 1 ≤ r) :
    Lowers (fun i => At D i G) r ↔ Acyclic G.d ∨ ¬ Compatible D u v :=
  ⟨fun h => necessary same (r := r) (fun t _ f => h (fun w => some (t w)) f),
    lower fin ports same hr⟩

theorem normalCriterion (fin : FiniteGraph V) (ports : FiniteGraph E) (same : Uniform G u v)
    (hr : 1 ≤ r) :
    NormalLowers (fun i => At D i G) r ↔ Acyclic G.d ∨ ¬ Compatible D u v :=
  ⟨necessary same,fun good t _ f => lower fin ports same hr good (fun w => some (t w)) f⟩

theorem walk_iff (fin : FiniteGraph V) (ports : FiniteGraph E) (same : Uniform G u v) :
    Success D G ↔ ¬ Acyclic G.d ∧ Compatible D u v := by
  constructor
  · rintro ⟨w,run⟩
    have no := Fold.Walk.obstruct w run (maximal D G) 1
    have bad := fun h => no ((normalCriterion fin ports same (Nat.le_refl _)).mpr h)
    exact ⟨fun a => bad (.inl a), Classical.byContradiction fun b => bad (.inr b)⟩
  · exact fun h => successful same h.2 h.1

theorem failure_iff (fin : FiniteGraph V) (ports : FiniteGraph E) (same : Uniform G u v)
    (hr : 1 ≤ r) :
    (¬ Lowers (fun i => At D i G) r) ↔ Success D G := by
  rw [criterion fin ports same hr,walk_iff fin ports same]
  constructor
  · intro h
    exact ⟨fun ac => h (.inl ac), Classical.byContradiction fun no => h (.inr no)⟩
  · rintro ⟨cyc,ok⟩ (ac|no)
    · exact cyc ac
    · exact no ok

theorem compatible_schedule (same : Uniform G u v) (ok : Compatible D u v)
    (fin : FiniteGraph V) : Schedulable D G ↔ Acyclic G.d ∨ Divides D v u := by
  constructor
  · intro s
    by_cases ac : Acyclic G.d
    · exact .inl ac
    · exact .inr (prefix_of_cycle same ok ac s)
  · rintro (ac|dv)
    · exact scheduled same ok fin ac
    · exact constant same dv

theorem compatible_sharing (fin : FiniteGraph V) (ports : FiniteGraph E)
    (same : Uniform G u v) (ok : Compatible D u v) :
    (∀ p, At D r G p ↔ AtOrder r G.d p) ↔ Acyclic G.d ∨ Divides D v u :=
  (Cyclic.criterion (D := D) (r := r) fin ports _ (fun _ e => e.test)
    (fun _ e => e)).trans (compatible_schedule same ok fin)

end TLCA12.Offset.Adapter
