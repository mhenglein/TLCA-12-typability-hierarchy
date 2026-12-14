import TLCA12.CrossTestReject
import TLCA12.CrossTestAccept

/-! Fix two forward lists sharing a possible target. The first is
nonempty. The second may be empty, yielding a one-list test. -/
namespace TLCA12.Offset.CrossTest
open FomegaCollapse Scheme Return WalkTest

variable {X V E : Type} {D : Alphabet X} {G : Diagram V E X}
  {s t : List X} {p : List E} {e : E} {v : V} {K : List Kind} {r : Nat}

variable {q h : List E} {w : List (E ⊕ E)} {f : E}

open PairShape.Probe

def JointEnd (D : Alphabet X) (G : Diagram V E X) (p q : List E) :=
  ∃ t s z, Path D G.give G.take p s t ∧ Path D G.give G.take q z t

def Target (G : Diagram V E X) (p q : List E) :=
  ∃ u w v, LongPath.Route G u p v ∧ LongPath.Route G w q v

theorem joint_iff : JointEnd D G p q ↔ Roots D G p.reverse q.reverse := by
  simp only [Roots,ends,List.reverse_reverse,JointEnd]
  exact ⟨fun ⟨t,s,z,a,b⟩ => ⟨t,⟨s,a⟩,z,b⟩,fun ⟨t,⟨s,a⟩,z,b⟩ => ⟨t,s,z,a,b⟩⟩

variable [DecidableEq E]

theorem target_iff : Target G p q ↔ Together G p.reverse q.reverse := by
  simp only [Target,Together,active,List.reverse_reverse]
  exact ⟨fun ⟨u,w,v,l,r⟩ => ⟨v,⟨u,l⟩,w,r⟩,fun ⟨v,⟨u,l⟩,w,r⟩ => ⟨u,w,v,l,r⟩⟩

def test (G : Diagram V E X) (p q : List E) := terms G p.reverse q.reverse

theorem fixed {Y : Type} (G : Diagram V E X) (a b : E → List Y) (p q : List E) :
    test (Diagram.mk G.slots G.src a b) p q = test G p q := unchanged G a b _ _

theorem normal (G : Diagram V E X) (ne : p ≠ []) (q : List E) (v : V) :
    ∃ x, test G p q v = some x ∧ x.Normal :=
  ⟨_,rfl,clean G (by simpa using ne : p.reverse ≠ []) _ _⟩

theorem avoid (route : Target G p q) (typed : At D r G (test G p q)) :
    ¬ JointEnd D G p q := fun h => reject (target_iff.mp route) typed (joint_iff.mp h)

theorem build (fin : FiniteInputs G) (no : ¬ JointEnd D G p q) :
    Dual.Literal D r G (test G p q) := by
  classical
  exact accept fin (fun h => no (joint_iff.mpr h))

theorem criterion (fin : FiniteInputs G) (route : Target G p q) :
    At D r G (test G p q) ↔ ¬ JointEnd D G p q :=
  ⟨avoid route,fun h => (build fin h).test⟩

theorem literal (fin : FiniteInputs G) (route : Target G p q) :
    Dual.Literal D r G (test G p q) ↔ ¬ JointEnd D G p q :=
  ⟨fun h => avoid route h.test,build fin⟩

end TLCA12.Offset.CrossTest
