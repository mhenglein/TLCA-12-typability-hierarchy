import TLCA12.SpanTestPeriod

/-! A cut replaces a time class by a variable beyond a fixed threshold. The choice depends only on the class. -/
namespace TLCA12.Offset.SpanTest.Tree

variable {X Y Z : Type}

variable {w : Pair X} {A B C : Tree X} {p q : Path} {k l : Int} {M i j : Int}

abbrev Label (X : Type) := X × Int
abbrev Name (X : Type) := Sum (Label X) (Label X)

def Boundary (w : Pair X) (M : Int) (A : Tree X) (j : Int) (z : Label X) :=
  Directed w A ∧ M < z.2 ∧ Same w A (z.2-j) (leaf z.1)

def Cut (w : Pair X) (M : Int) (A : Tree X) (j : Int) :=
  ∃ z, Boundary w M A j z

def Opened (w : Pair X) (M : Int) (A : Tree X) (i j : Int) :=
  ¬ Cut w.rev M A (-i) ∧ ¬ Cut w M A j

theorem Boundary.pass {z : Label X} (a : Boundary w M A j z) (h : Same w A k B) :
    Boundary w M B (j+k) z :=
  ⟨a.1.pass h,a.2.1,by rw [show z.2-(j+k) = -k+(z.2-j) by omega]; exact h.symm.trans a.2.2⟩

theorem Loc.boundaries (h : Same w A k B) (M j : Int) :
    Boundary w M A j = Boundary w M B (j+k) := by
  funext z
  apply propext
  refine ⟨fun a => a.pass h,fun a => ?_⟩
  have b := a.pass h.symm
  rwa [show j+k+-k = j by omega] at b

theorem Loc.cuts (h : Same w A k B) (M j : Int) : Cut w M A j ↔ Cut w M B (j+k) := by
  unfold Cut
  rw [h.boundaries]

theorem Opened.pass (e : Opened w M A i j) (h : Same w A k B) :
    Opened w M B (i+k) (j+k) := by
  unfold Opened
  rw [show -(i+k) = -i+-k by omega,← h.flip.cuts,← h.cuts]
  exact e

theorem Cut.bias (a : Cut w M A j) : Bias w A := by
  obtain ⟨_,b⟩ := a
  exact b.1.1

theorem Cut.excludes (a : Cut w M A j) : ¬ Bias w.rev A := by
  obtain ⟨_,b⟩ := a
  exact b.1.2

theorem Cut.earlier (a : Cut w M A j) (e : j ≤ i) : Cut w M A i := by
  obtain ⟨⟨x,r⟩,h,b,g⟩ := a
  refine ⟨(x,r-j+i),h,?_,?_⟩
  · change M < r at b
    dsimp; omega
  · dsimp
    rw [show r-j+i-i = r-j by omega]
    exact g

theorem Opened.inward {i' j' : Int} (h : Opened w M A i j) (a : i ≤ i') (b : j' ≤ j) :
    Opened w M A i' j' :=
  ⟨fun c => h.1 (c.earlier (by omega)),fun c => h.2 (c.earlier b)⟩

end TLCA12.Offset.SpanTest.Tree
