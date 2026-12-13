import TLCA12.OffsetCycle
import TLCA12.OffsetLower

/-!
A criterion for any requirement between exact sharing and the
specified variable tests. This includes stricter tests such as
conversion at the endpoints, or extra equations on the actions.
-/
namespace TLCA12.Offset
open FomegaCollapse Scheme Network

abbrev Requirement (V : Type) := Nat → (V → Option Tm) → Prop

def Between (D : Alphabet X) (G : Diagram V E X) (R : Requirement V) :=
  (∀ {i p}, AtOrder i G.d p → R i p) ∧ (∀ {i p}, R i p → At D i G p)

def Lowers (R : Requirement V) (r : Nat) :=
  ∀ p, (∃ i, R i p) → R r p

def NormalLowers (R : Requirement V) (r : Nat) :=
  ∀ t : V → Tm, (∀ v, (t v).Normal) →
    (∃ i, R i (fun v => some (t v))) → R r (fun v => some (t v))

variable {V E X : Type} {r : Nat} {D : Alphabet X}
  {G : Diagram V E X} {R : Requirement V} {p : V → Option Tm}

theorem Between.iff_order (h : Between D G R) (s : Schedulable D G) :
    R r p ↔ AtOrder r G.d p :=
  ⟨fun f => (Offset.iff_order s).mp (h.2 f),h.1⟩

/-- Construct the very same labelling at the two extremes. An arbitrary
witness for one of the intermediate requirements would then give runs. -/
theorem Between.hierarchy (h : Between D G R) (cross : Cross D G)
    (cyc : ¬ Acyclic G.d) (j : Nat) :
    ∃ t : V → Tm, (∀ v, (t v).Normal) ∧
      ∀ i, R i (fun v => some (t v)) ↔ j < i := by
  classical
  obtain ⟨c⟩ := circuit cyc
  obtain ⟨b,hb⟩ : ∃ b, Tm.witness j = .lam b := ⟨_,rfl⟩
  have hn := Tm.witness_normal j
  rw [hb] at hn
  refine ⟨c.label b,c.normal hn,fun i => ⟨fun f => ?_,fun e => ?_⟩⟩
  · have run := backwards c cross (h.2 f)
    rw [← hb] at run
    exact (Scheme.hierarchy i j).2.2.mp run
  · apply h.1
    apply c.forward
    rw [← hb]
    exact (witness_exact_order j i).mpr e

theorem Between.suffices (h : Between D G R) (fin : FiniteGraph V)
    (joint : Joint D G) (acyclic : Acyclic G.d) (hr : 1 ≤ r) : Lowers R r := by
  rintro p ⟨i,f⟩
  have src := (h.iff_order (possible fin acyclic joint)).mp f
  exact h.1 ((Network.classification fin hr).mpr acyclic p src.omega)

theorem Between.necessary (h : Between D G R) (cross : Cross D G)
    (hl : NormalLowers R r) : Acyclic G.d := by
  apply Classical.byContradiction
  intro cyc
  obtain ⟨t,n,cut⟩ := h.hierarchy cross cyc r
  exact Nat.lt_irrefl r ((cut r).mp
    (hl t n ⟨r+1,(cut _).mpr (Nat.lt_succ_self _)⟩))

theorem Between.criterion (h : Between D G R) (fin : FiniteGraph V)
    (joint : Joint D G) (hr : 1 ≤ r) : Lowers R r ↔ Acyclic G.d :=
  ⟨fun hl => h.necessary joint.1 (r := r) (fun _ _ => hl _),
    fun ac => h.suffices fin joint ac hr⟩

theorem Between.normal (h : Between D G R) (fin : FiniteGraph V)
    (joint : Joint D G) (hr : 1 ≤ r) : NormalLowers R r ↔ Acyclic G.d :=
  ⟨h.necessary joint.1,fun ac _ _ => h.suffices fin joint ac hr _⟩

theorem maximal (D : Alphabet X) (G : Diagram V E X) :
    Between D G (fun i => At D i G) := ⟨fun f => free D f,fun f => f⟩

theorem hierarchy (cross : Cross D G) (cyc : ¬ Acyclic G.d) (j : Nat) :
    ∃ t : V → Tm, (∀ v, (t v).Normal) ∧
      ∀ i, At D i G (fun v => some (t v)) ↔ j < i :=
  (maximal D G).hierarchy cross cyc j

theorem classification (fin : FiniteGraph V) (joint : Joint D G) (hr : 1 ≤ r) :
    Lowers (fun i => At D i G) r ↔ Acyclic G.d :=
  (maximal D G).criterion fin joint hr

end TLCA12.Offset
