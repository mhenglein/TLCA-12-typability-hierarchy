import TLCA12.ReturnCircuit

/-! A repeatable return through selected ports gives the entire
strict order hierarchy, even if the substitutions are retained. -/
namespace TLCA12.Offset.Return
open FomegaCollapse Network Scheme

variable {X V E : Type} {G : Diagram V E X} {D : Alphabet X}
  {R : Requirement V} {r : Nat} {es : List E}

def Feedback (D : Alphabet X) (G : Diagram V E X) :=
  ∃ (p : Selection G) (es : List E), p.Lap es ∧ Twice D G.give G.take es

variable [DecidableEq X]

theorem hierarchy (between : Between D G R) (loop : Feedback D G) (j : Nat) :
    ∃ t : V → Tm, (∀ v, (t v).Normal) ∧
      ∀ i, R i (fun v => some (t v)) ↔ j < i := by
  classical
  obtain ⟨p,es,lap,twice⟩ := loop
  obtain ⟨s,t,move,ok⟩ := compatible_path_iff.mpr twice
  obtain ⟨b,hb⟩ : ∃ b, Tm.witness j = .lam b := ⟨_,rfl⟩
  have normal := Tm.witness_normal j
  rw [hb] at normal
  refine ⟨p.program b,p.normal normal,fun i => ⟨fun h => ?_,fun hi => ?_⟩⟩
  · have typed := p.arrow lap move (between.2 h)
    rw [← hb] at typed
    exact (exactOrder ok i j).mp typed
  · apply between.1
    apply p.forward
    rw [← hb]
    exact (witness_exact_order j i).mpr hi

theorem obstruct (between : Between D G R) (loop : Feedback D G) :
    ¬ NormalLowers R r := by
  obtain ⟨t,n,cut⟩ := hierarchy between loop r
  intro all
  exact Nat.lt_irrefl r ((cut r).mp (all t n ⟨r+1,(cut _).mpr (Nat.lt_succ_self _)⟩))

end TLCA12.Offset.Return
