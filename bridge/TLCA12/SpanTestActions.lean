import TLCA12.SpanTestPure

/-! Each action on the boundary advances one step in its own direction. Even unused names have closed images. -/
namespace TLCA12.Offset.SpanTest.Tree

variable {X Y Z : Type}

variable {w : Pair X} {A B C : Tree X} {p q : Path} {k l : Int} {M i j : Int}

variable {U V : Tree (Name X)}

def freePart : Name X → Tree (Label X)
  | .inl z => leaf z
  | .inr _ => unitTy

def boundPart : Name X → Tree (Label X)
  | .inl _ => unitTy
  | .inr z => leaf z

def freeName (z : Label X) : Tree (Name X) := leaf (.inl z)
def boundName (z : Label X) : Tree (Name X) := leaf (.inr z)

noncomputable def advance (w : Pair X) (M : Int) (z : Label X) :=
  act freePart (value w M (leaf z.1) (-z.2+1) 0)

noncomputable def retreat (w : Pair X) (M : Int) (z : Label X) :=
  act boundPart (value w M (leaf z.1) 0 (z.2-1))

theorem advance.ok (w : Pair X) (M : Int) (z : Label X) : Closed 0 (advance w M z) := by
  unfold advance
  rw [closed_act (s := freePart) (by intro x; cases x; exact True.intro; exact Nat.succ_pos _)]
  exact (evaluates _ _ _ _ _).closed trivial

theorem retreat.ok (w : Pair X) (M : Int) (z : Label X) : Closed 0 (retreat w M z) := by
  unfold retreat
  rw [closed_act (s := boundPart) (by intro x; cases x; exact Nat.succ_pos _; exact True.intro)]
  exact (evaluates _ _ _ _ _).closed trivial

theorem Cut.advanceAt (c : Cut w.rev M A (-i)) (j : Int) :
    Eval w M A (i+1) j (act freeName (advance w M c.choose)) := by
  let z := c.choose
  have b : Boundary w.rev M A (-i) z := c.choose_spec
  have h := b.2.2.flip
  have d := b.1.1.pass b.2.2
  let δ := fun x : Name X => act freeName (freePart x)
  obtain ⟨e,f⟩ := (evaluates w M (leaf z.1) (-z.2+1) 0).onlyFree d
    (j+ -(z.2- -i)) δ (fun _ => rfl)
  have g := e.pass h.symm
  rw [show -z.2+1+ - -(z.2- -i) = i+1 by omega,
    show j+ -(z.2- -i)+ - -(z.2- -i) = j by omega] at g
  unfold advance
  rw [act_act,f]
  exact g

theorem Cut.retreatAt (c : Cut w M A j) (i : Int) :
    Eval w M A i (j-1) (act boundName (retreat w M c.choose)) := by
  let z := c.choose
  have b : Boundary w M A j z := c.choose_spec
  have h := b.2.2
  have d := b.1.1.pass h
  let δ := fun x : Name X => act boundName (boundPart x)
  obtain ⟨e,f⟩ := (evaluates w M (leaf z.1) 0 (z.2-1)).onlyBound d
    (i+(z.2-j)) δ (fun _ => rfl)
  have g := e.pass h.symm
  rw [show i+(z.2-j)+ -(z.2-j) = i by omega,
    show z.2-1+ -(z.2-j) = j-1 by omega] at g
  unfold retreat
  rw [act_act,f]
  exact g

end TLCA12.Offset.SpanTest.Tree
