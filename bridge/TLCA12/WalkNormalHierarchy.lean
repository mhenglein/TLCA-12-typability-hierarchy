import TLCA12.WalkNormalProgram
import TLCA12.FoldExample
import TLCA12.FoldProject

/-! The closed-walk hierarchy can be realized without redexes. -/
namespace TLCA12.Offset.Fold.Walk
open FomegaCollapse Network Scheme Return

variable {X E V : Type} {G : Diagram V E X} {p : Layout G}
  {D : Alphabet X} {R : Requirement V} [DecidableEq X]

theorem expanded (loop : Feedback D p.expand) (j : Nat) :
    ∃ t : V → Tm, (∀ v, (t v).Normal) ∧ Threshold D G j t := by
  classical
  obtain ⟨c,es,lap,twice⟩ := loop
  obtain ⟨s,t,move,ok⟩ := compatible_path_iff.mpr twice
  obtain ⟨b,hb⟩ : ∃ b, Tm.witness j = .lam b := ⟨_,rfl⟩
  have norm := Tm.witness_normal j
  rw [hb] at norm
  have clean : plug b (.var 0) = b := by
    have h := (witness_exact_order j (j+1)).mpr (Nat.lt_succ_self j)
    rw [hb] at h
    obtain ⟨K,T,use⟩ := h
    exact unchanged use.inv_lam
  refine ⟨program c b,program_normal c norm,fun R between i => ⟨fun h => ?_,fun hi => ?_⟩⟩
  · have typed := backward c lap move clean (between.2 h)
    rw [← hb] at typed
    exact (exactOrder ok i j).mp typed
  · apply between.1
    apply forward c
    rw [← hb]
    exact (witness_exact_order j i).mpr hi

theorem hierarchy (w : Tour G) (run : Twice D G.give G.take w.ports) (j : Nat) :
    ∃ t : V → Tm, (∀ v, (t v).Normal) ∧ Threshold D G j t :=
  expanded (w.feedback run) j

theorem obstruct (w : Tour G) (run : Twice D G.give G.take w.ports)
    (h : Between D G R) (i : Nat) : ¬ NormalLowers R i := by
  obtain ⟨t,n,cut⟩ := hierarchy w run i
  intro all
  exact Nat.lt_irrefl i ((cut R h i).mp (all t n ⟨i+1,(cut R h _).mpr (Nat.lt_succ_self _)⟩))

theorem strict : ¬ Feedback allDep opposite ∧
    ∀ j, ∃ t : Unit → Tm, (∀ v, (t v).Normal) ∧ Threshold allDep opposite j t :=
  ⟨no_simple,hierarchy both alternating⟩

end TLCA12.Offset.Fold.Walk
