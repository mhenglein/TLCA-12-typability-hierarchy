import TLCA12.PairShapeSharing

/-! The exact criterion for preserving ordinary sharing, stated
directly on the wiring and the two endpoint words. -/
namespace TLCA12.Offset.PairShape
open FomegaCollapse Network Scheme Adapter

variable {V E X : Type} {d : V → List V} {G : Diagram V E X}
  {p : V → Option Tm} {r : Nat}

variable [DecidableEq X] {D : Alphabet X} {a b : List X}

theorem sharing (same : Uniform G a b) (r : Nat) :
    (∀ p, At D r G p ↔ AtOrder r G.d p) ↔
      Divides D b a ∨ (Compatible D a b ∧ Heights G.d) ∨ Shallow G := by
  constructor
  · intro h
    by_cases div : Divides D b a
    · exact .inl div
    by_cases ok : Compatible D a b
    · refine .inr (.inl ⟨ok,(one_boundary G r).mp ?_⟩)
      exact fun p g => (h p).mp (fromOne same div g)
    · exact .inr (.inr ((free_boundary G r).mp (fun p g =>
        (h p).mp ((any_iff same ok).mpr g))))
  · rintro (div|⟨ok,height⟩|short) p
    · exact ordinary_iff same div
    · exact ⟨fun g => (two_ordinary height).mp (compatible same ok g),Offset.free D⟩
    · exact Offset.iff_order (shortSchedule same short)

omit [DecidableEq X] in
theorem universal_small (G : Diagram V E X) (bad : ¬ Heights G.d) :
    ∃ m : V → Tm, (∀ v, (m v).Normal ∧ (m v).nodes = 2) ∧
      ¬ Unbounded G.d (fun v => some (m v)) ∧
      ∀ (Y : Type) [DecidableEq Y] (D : Alphabet Y) (a b : List Y) (r : Nat),
        At D r (withWords G a b) (fun v => some (m v)) ↔ ¬ Divides D b a := by
  obtain ⟨m,normal,all,no⟩ := small G bad
  refine ⟨m,normal,no,?_⟩
  intro Y _ D a b r
  have same : Uniform (withWords G a b) a b := ⟨fun _ => rfl,fun _ => rfl⟩
  refine ⟨fun h div => no ((ordinary_iff same div).mp h).omega,fun div => ?_⟩
  apply fromOne same div
  obtain ⟨K,t,A,B,g⟩ := all r
  exact ⟨K,t,A,B,g.bounded,g.first,g.second,g.out,g.input,g.term,g.edge⟩

end TLCA12.Offset.PairShape
