import TLCA12.PairShapeFree

/-! At every fixed order a uniform pair gives at most four
conditions on the same network. We do not assume these conditions
are pairwise distinct. -/
namespace TLCA12.Offset.PairShape
open FomegaCollapse Scheme LiftSite Network

open Adapter

variable {V E X : Type} {D : Alphabet X} {r : Nat} {G : Diagram V E X}
  {p : V → Option Tm} {a b : List X} [DecidableEq X]

omit [DecidableEq X] in
theorem ordinary_iff (same : Uniform G a b) (div : Divides D b a) :
    At D r G p ↔ AtOrder r G.d p :=
  Offset.iff_order (constant same div)

theorem one_iff (same : Uniform G a b) (div : Divides D a b) (back : ¬ Divides D b a) :
    At D r G p ↔ One G p r := by
  obtain ⟨y,eq⟩ := div
  have ne : y ≠ [] := by
    rintro rfl
    rw [List.append_nil] at eq
    exact back ⟨[],by rw [List.append_nil]; exact eq.symm⟩
  obtain ⟨f,n,diff⟩ := single same eq ne
  exact ⟨ordered same eq,one D diff⟩

theorem two_iff (same : Uniform G a b) (ok : Compatible D a b)
    (left : ¬ Divides D b a) (right : ¬ Divides D a b) :
    At D r G p ↔ Two G p r := by
  obtain ⟨w,x,y,ha,hb,ind⟩ := Scheme.factor ok
  have nx : x ≠ [] := by
    rintro rfl
    rw [List.append_nil] at ha
    exact right ⟨y,hb.trans (ha.symm.post _)⟩
  have ny : y ≠ [] := by
    rintro rfl
    rw [List.append_nil] at hb
    exact left ⟨x,ha.trans (hb.symm.post _)⟩
  obtain ⟨f,m,n,diff⟩ := both same ha hb ind nx ny
  exact ⟨compatible same ok,two D diff⟩

theorem any_iff (same : Uniform G a b) (inc : ¬ Compatible D a b) :
    At D r G p ↔ AnyPair G p r :=
  ⟨forget same,unrestricted same inc⟩

theorem criterion (same : Uniform G a b) :
    At D r G p ↔
      (Divides D b a ∧ AtOrder r G.d p) ∨
      (¬ Divides D b a ∧ Divides D a b ∧ One G p r) ∨
      (¬ Divides D b a ∧ ¬ Divides D a b ∧ Compatible D a b ∧ Two G p r) ∨
      (¬ Compatible D a b ∧ AnyPair G p r) := by
  constructor
  · intro h
    by_cases l : Divides D b a
    · exact .inl ⟨l,(ordinary_iff same l).mp h⟩
    by_cases q : Divides D a b
    · exact .inr (.inl ⟨l,q,(one_iff same q l).mp h⟩)
    by_cases ok : Compatible D a b
    · exact .inr (.inr (.inl ⟨l,q,ok,(two_iff same ok l q).mp h⟩))
    exact .inr (.inr (.inr ⟨ok,forget same h⟩))
  · rintro (⟨l,h⟩|⟨l,q,h⟩|⟨l,q,ok,h⟩|⟨no,h⟩)
    · exact (ordinary_iff same l).mpr h
    · exact (one_iff same q l).mpr h
    · exact (two_iff same ok l q).mpr h
    · exact (any_iff same no).mpr h

end TLCA12.Offset.PairShape
