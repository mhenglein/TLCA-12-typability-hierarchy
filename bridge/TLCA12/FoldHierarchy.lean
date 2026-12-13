import TLCA12.FoldLap
import TLCA12.FoldReflect

/-! One total program per threshold works for every predicate
between ordinary sharing and the full substituted variable tests. -/
namespace TLCA12.Offset.Fold
open FomegaCollapse Network Scheme Return

variable {V E X : Type} [DecidableEq X] {G : Diagram V E X} {p : Layout G}
  {D : Alphabet X} {R : Requirement V}

def Threshold (D : Alphabet X) (G : Diagram V E X) (j : Nat) (t : V → Tm) :=
  ∀ R, Between D G R → ∀ i, R i (fun v => some (t v)) ↔ j < i

theorem Layout.threshold (loop : Feedback D p.expand) (j : Nat) :
    ∃ t, Threshold D G j t := by
  classical
  obtain ⟨c,es,lap,twice⟩ := loop
  obtain ⟨s,t,move,ok⟩ := compatible_path_iff.mpr twice
  obtain ⟨b,hb⟩ : ∃ b, Tm.witness j = .lam b := ⟨_,rfl⟩
  refine ⟨p.program (c.program b),fun R between i => ⟨fun h => ?_,fun hi => ?_⟩⟩
  · have typed := c.arrow lap move (Layout.backward (between.2 h))
    rw [← hb] at typed
    exact (exactOrder ok i j).mp typed
  · apply between.1
    apply Layout.forward
    apply c.forward
    rw [← hb]
    exact (witness_exact_order j i).mpr hi

theorem Tour.threshold (w : Tour G) (run : Twice D G.give G.take w.ports) (j : Nat) :
    ∃ t, Threshold D G j t :=
  Layout.threshold (w.feedback run) j

theorem Tour.obstruct (w : Tour G) (run : Twice D G.give G.take w.ports)
    (h : Between D G R) (i : Nat) : ¬ Lowers R i := by
  obtain ⟨t,cut⟩ := w.threshold run i
  intro all
  exact Nat.lt_irrefl i ((cut R h i).mp (all _ ⟨i+1,(cut R h _).mpr (Nat.lt_succ_self _)⟩))

end TLCA12.Offset.Fold
