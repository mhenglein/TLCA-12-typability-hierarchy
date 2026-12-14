import TLCA12.SpanTestImplication

/-! A fixed pair of total normal labellings decides every implication. The first uses two nodes per vertex. -/
namespace TLCA12.Offset.SpanTest
open FomegaCollapse Scheme Network Adapter PairShape

variable {X Y Z V E : Type} {G : Diagram V E X} {p : V → Option Tm}
  {D : Alphabet Y} {F : Alphabet Z} {a b : List Y} {c d : List Z}

def Enough (G : Diagram V E X) (m : V → Option Tm) :=
  ∀ (Y Z : Type) [DecidableEq Y] [DecidableEq Z]
    (D : Alphabet Y) (a b : List Y) (F : Alphabet Z) (c d : List Z),
    (∀ p, Accepts G D a b p → Accepts G F c d p) ↔
      (Accepts G D a b m → Accepts G F c d m)

theorem twoTests (G : Diagram V E X) :
    ∃ m n : V → Tm, (∀ v, (m v).Normal ∧ (m v).nodes = 2 ∧ (n v).Normal) ∧
      ∀ (Y Z : Type) [DecidableEq Y] [DecidableEq Z]
        (D : Alphabet Y) (a b : List Y) (F : Alphabet Z) (c d : List Z),
      (∀ p, Accepts G D a b p → Accepts G F c d p) ↔
        (Accepts G D a b (fun v => some (m v)) → Accepts G F c d (fun v => some (m v))) ∧
        (Accepts G D a b (fun v => some (n v)) → Accepts G F c d (fun v => some (n v))) := by
  by_cases h : Heights G.d
  · refine ⟨fun _ => Network.identity,Probe.program G.d,
      fun v => ⟨trivial,rfl,Probe.normal _ v⟩,?_⟩
    intro Y Z _ _ D a b F c d
    exact ⟨fun g => ⟨g _,g _⟩,fun ⟨_,r⟩ =>
      implication.mpr ⟨fun u => (u h).elim,fromProbe r⟩⟩
  obtain ⟨m,g,_,v⟩ := universal_small G h
  refine ⟨m,Probe.program G.d,fun x => ⟨(g x).1,(g x).2,Probe.normal _ x⟩,?_⟩
  intro Y Z _ _ D a b F c d
  refine ⟨fun g => ⟨g _,g _⟩,fun ⟨l,r⟩ => implication.mpr ⟨?_,fromProbe r⟩⟩
  intro _ pref
  apply Classical.byContradiction
  intro u
  exact (v Z F c d 0).mp (l ((v Y D a b 0).mpr u)) pref

end TLCA12.Offset.SpanTest
