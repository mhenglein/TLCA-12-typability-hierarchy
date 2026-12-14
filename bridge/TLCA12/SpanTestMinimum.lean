import TLCA12.SpanTestTests

/-! The optimal number of yes-or-no tests of a uniform typing condition is zero, one or two. -/
namespace TLCA12.Offset.SpanTest
open FomegaCollapse Scheme Network Adapter PairShape

variable {X Y Z V E : Type} {G : Diagram V E X} {p : V → Option Tm}
  {D : Alphabet Y} {F : Alphabet Z} {a b : List Y} {c d : List Z}

theorem allSame (G : Diagram V E X) :
    (∀ (Y Z : Type) [DecidableEq Y] [DecidableEq Z]
      (D : Alphabet Y) (a b : List Y) (F : Alphabet Z) (c d : List Z),
      ∀ p, Accepts G D a b p → Accepts G F c d p) ↔ Shallow G := by
  constructor
  · intro g
    apply (boundary G 0).mp
    intro p a
    exact commuting_test.mpr
      (g Bool Bool Checks.any [false] [true] Checks.commuting [false] [true] p (free_test.mp a))
  · intro s Y Z _ _ D a b F c d p h
    exact Offset.free F ((any_ordinary s).mp (three.mp h).1)

theorem sameWords :
    Accepts G Checks.any [] [] p ↔ AtOrder 0 G.d p :=
  ordinary_iff (constantWords G [] []) ⟨[],.refl _⟩

theorem optimal (G : Diagram V E X) : (∃ m, Enough G m) ↔ Heights G.d := by
  constructor
  · rintro ⟨m,e⟩
    apply (one_boundary G 0).mp
    by_cases r : Two G m 0
    · have s := (boundary G 0).mp (fun p a => commuting_test.mpr
        ((e Bool Bool Checks.any [false] [true] Checks.commuting [false] [true]).mpr
          (fun _ => commuting_test.mp r) p (free_test.mp a)))
      exact fun _ h => (any_ordinary s).mp h.two.any
    · intro p h
      apply sameWords.mp
      apply (e Bool Bool Checks.commuting [false] [true] Checks.any [] []).mpr
        (fun g => (r (commuting_test.mpr g)).elim) p
      exact commuting_test.mp h.two
  · intro h
    refine ⟨Probe.labels G.d,?_⟩
    intro Y Z _ _ D a b F c d
    exact ⟨fun g => g _,fun r => implication.mpr ⟨fun u => (u h).elim,fromProbe r⟩⟩

end TLCA12.Offset.SpanTest
