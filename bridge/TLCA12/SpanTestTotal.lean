import TLCA12.SpanTestDescent

/-! Existence and uniqueness of finite evaluation at any two times. -/
namespace TLCA12.Offset.SpanTest.Tree

variable {X Y Z : Type}

variable {w : Pair X} {A B C : Tree X} {p q : Path} {k l : Int} {M i j : Int}

variable {U V : Tree (Name X)}

theorem Lost.impossible (u : Lost w M) : False := by
  let f : Nat → Lost w M := Nat.rec u (fun _ v => v.next.choose)
  have step : ∀ n, Lost.Desc (f n) (f (n+1)) := fun n => (f n).next.choose_spec
  have seq : ∀ m n, m < n → Lost.Desc (f m) (f n) := by
    intro m n h
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show m+1 ≤ n from h)
    induction k with
    | zero => exact step m
    | succ k ih => exact (ih (by omega)).trans (step _)
  let P := fun x i n => (f i).x = x ∧ (f i).cost = n
  obtain ⟨x,i,j,n,a,h,⟨e,e'⟩,d,d'⟩ := revisit w.xs P
    (fun i => ⟨(f i).x,w.fin _,(f i).cost,rfl,rfl⟩)
  have lt := (seq i j h).cheaper (e.trans d.symm)
  omega

theorem total (w : Pair X) (M : Int) (A : Tree X) (i j : Int) :
    ∃ U, Eval w M A i j U := by
  apply Classical.byContradiction
  intro e
  have b : Bad w M A i j := fun U g => e ⟨U,g⟩
  obtain ⟨x,_,_,h⟩ := b.leafBelow
  exact Lost.impossible ⟨x,i,j,h⟩

noncomputable def value (w : Pair X) (M : Int) (A : Tree X) (i j : Int) :=
  (total w M A i j).choose

theorem evaluates (w : Pair X) (M : Int) (A : Tree X) (i j : Int) :
    Eval w M A i j (value w M A i j) := (total w M A i j).choose_spec

theorem Eval.eq (u : Eval w M A i j U) : U = value w M A i j :=
  u.agree (evaluates _ _ _ _ _)

theorem Loc.values (h : Same w A k B) (M i j : Int) :
    value w M A i j = value w M B (i+k) (j+k) :=
  ((evaluates w M A i j).pass h).eq

theorem Eval.closed (u : Eval w M A i j U) {n : Nat} (f : Closed n A) : Closed n U := by
  induction u generalizing n with
  | free | bind => trivial
  | base => exact Nat.succ_pos _
  | index _ h => exact (h.scopeEq n).mp f
  | arrow _ h _ _ b c =>
    have g := (h.scopeEq n).mp f
    exact ⟨b g.1,c g.2⟩
  | quant _ h _ a => exact a ((h.scopeEq n).mp f)

end TLCA12.Offset.SpanTest.Tree
