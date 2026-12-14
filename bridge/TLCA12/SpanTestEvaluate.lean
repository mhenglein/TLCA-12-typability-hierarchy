import TLCA12.SpanTestCut

/-! Two times control the two variable blocks. Any finite composite spelling may be used at an open node. -/
namespace TLCA12.Offset.SpanTest.Tree

variable {X Y Z : Type}

variable {w : Pair X} {A B C : Tree X} {p q : Path} {k l : Int} {M i j : Int}

def Blank (w : Pair X) (A : Tree X) :=
  ∀ k B, Same w A k B → ∃ x, B = leaf x

theorem Blank.pass (h : Blank w A) (f : Same w A k B) : Blank w B :=
  fun _ _ g => h _ _ (f.trans g)

def unitTy : Tree X := all (idx 0)

inductive Eval (w : Pair X) (M : Int) : Tree X → Int → Int → Tree (Name X) → Prop
  | free {A : Tree X} {i j : Int} (f : Cut w.rev M A (-i)) : Eval w M A i j (leaf (.inl f.choose))
  | bind {A : Tree X} {i j : Int} (f : Cut w M A j) : Eval w M A i j (leaf (.inr f.choose))
  | base {A : Tree X} {i j : Int} (e : Opened w M A i j) (h : Blank w A) : Eval w M A i j unitTy
  | index {A : Tree X} {i j k : Int} {n : Nat} (e : Opened w M A i j) (h : Same w A k (idx n)) :
      Eval w M A i j (idx n)
  | arrow {A : Tree X} {i j k : Int} {B C : Tree X} {L R : Tree (Name X)} (e : Opened w M A i j) (h : Same w A k (arr B C))
      (a : Eval w M B (i+k) (j+k) L) (b : Eval w M C (i+k) (j+k) R) :
      Eval w M A i j (arr L R)
  | quant {A : Tree X} {i j k : Int} {B : Tree X} {L : Tree (Name X)} (e : Opened w M A i j) (h : Same w A k (all B))
      (a : Eval w M B (i+k) (j+k) L) :
      Eval w M A i j (all L)

variable {U : Tree (Name X)}

theorem chooseEq {P Q : X → Prop} (h : ∃ z, P z) (g : ∃ z, Q z) (e : P = Q) :
    h.choose = g.choose := by
  subst Q
  rfl

theorem Eval.pass (u : Eval w M A i j U) (f : Same w A k B) :
    Eval w M B (i+k) (j+k) U := by
  cases u with
  | free c =>
    have e := f.flip.boundaries M (-i)
    rw [show -i+-k = -(i+k) by omega] at e
    have a : Cut w.rev M B (-(i+k)) := by unfold Cut; rw [← e]; exact c
    rw [chooseEq c a e]; exact .free a
  | bind c =>
    have a := (f.cuts M j).mp c
    rw [chooseEq c a (f.boundaries _ _)]; exact .bind a
  | base e h => exact .base (e.pass f) (h.pass f)
  | index e h => exact .index (e.pass f) (f.symm.trans h)
  | @arrow _ _ _ d _ _ _ _ e h a b =>
    apply Eval.arrow (e.pass f) (f.symm.trans h)
    · rw [show i+k+(-k+d) = i+d by omega,show j+k+(-k+d) = j+d by omega]; exact a
    · rw [show i+k+(-k+d) = i+d by omega,show j+k+(-k+d) = j+d by omega]; exact b
  | @quant _ _ _ d _ _ e h a =>
    apply Eval.quant (e.pass f) (f.symm.trans h)
    rw [show i+k+(-k+d) = i+d by omega,show j+k+(-k+d) = j+d by omega]; exact a

end TLCA12.Offset.SpanTest.Tree
