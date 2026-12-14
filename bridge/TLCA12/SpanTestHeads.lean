import TLCA12.SpanTestEvaluate

/-! Finite observations reflect the root symbol and preserve the scope of bound indices. -/
namespace TLCA12.Offset.SpanTest.Tree

variable {X Y Z : Type}

variable {w : Pair X} {A B C : Tree X} {p q : Path} {k l : Int} {M i j : Int}

theorem view.act (w : Pair X) (i j : Int) (A : Tree X) :
    view w i j A = Tree.act (fun x => view w i j (leaf x)) A := by
  unfold view
  rw [run.eq_act w.s,run.eq_act w.t,act_act]
  simp only [run.eq_act,Tree.act]

theorem scope (w : Pair X) (i j : Int) (A : Tree X) (n : Nat) :
    Closed n (view w i j A) ↔ Closed n A := by
  have d : ∀ (s : Action X), (∀ x, Closed 0 (s x)) → ∀ m B, Closed n (run s m B) ↔ Closed n B := by
    intro s e m B
    induction m with
    | zero => rfl
    | succ m ih => rw [run,closed_act e,ih]
  unfold view
  rw [d _ w.right,d _ w.left]

theorem Loc.scopeEq (h : Same w A k B) (n : Nat) : Closed n A ↔ Closed n B := by
  obtain ⟨m,f⟩ := h
  have e := ((f m m (Int.le_refl _) (Int.le_refl _)).unique .root).symm
  rw [← scope w m m A,e,scope]

def Rigid : Tree X → Prop
  | leaf _ => False
  | _ => True

def top : Tree X → Nat
  | leaf _ => 0
  | arr _ _ => 1
  | all _ => 2
  | idx n => n+3

theorem top.view (a : Rigid A) (w : Pair X) (i j : Int) :
    top (Tree.view w i j A) = top A := by
  rw [Tree.view.act]
  cases A <;> first | rfl | exact a.elim

theorem Loc.topEq (h : Same w A k B) (g : Same w A l C) (a : Rigid B) (b : Rigid C) :
    top B = top C := by
  obtain ⟨m,f⟩ := h.symm.trans g
  have e := ((f m m (Int.le_refl _) (Int.le_refl _)).unique .root).symm
  rw [← top.view a w m m,e,top.view b]

theorem Blank.no (b : Blank w A) (e : Same w A k B) (h : Rigid B) : False := by
  obtain ⟨_,rfl⟩ := b _ _ e
  exact h

end TLCA12.Offset.SpanTest.Tree
