import TLCA12.SpanTestRecur

/-! A strict occurrence after exchanging two commuting actions forces unequal powers to agree after a delay. -/
namespace TLCA12.Offset.SpanTest.Tree

variable {X Y Z : Type}

variable {s t : Action X} {A B : Tree X} {p : Path}

theorem inheritEq (e : At A p B) {a b : Nat} (h : run s a A = run t b A) :
    run s a B = run t b B := by
  have u := e.runBoth s a
  rw [h] at u
  exact u.unique (e.runBoth t b)

theorem afterLeft (c : Comm s t) {a b : Nat} (h : run s a A = run t b A) (m : Nat) :
    run s a (run s m A) = run t b (run s m A) := by
  rw [← run.add,Nat.add_comm,run.add,h,c.run]

theorem delay (c : Comm s t) (e : At (act s A) p (act t A))
    {i n a b : Nat} {x : X} {q : Path} (f : q <+: p)
    (u : At (run t i A) (copies p n ++ q) (leaf x))
    (g : run s a (leaf x) = run t b (leaf x)) :
    ∃ m, run s a (run t m A) = run t b (run t m A) := by
  obtain ⟨r,rfl⟩ := f
  have h := descend c e i (n+1)
  rw [copies.add,show copies (q ++ r) 1 = q ++ r by simp [copies],← List.append_assoc] at h
  exact ⟨i+(n+1),inheritEq ((u.runBoth s (n+1)).drop h) (afterLeft c g _)⟩

theorem unequal (xs : List X) (fin : ∀ x, x ∈ xs)
    (c : Comm s t) (e : At (act s A) p (act t A)) (h : p ≠ []) :
    ∃ a b m, a < b ∧ run s a (run t m A) = run t b (run t m A) := by
  let P := fun (z : X × Path) (i n : Nat) =>
    z.2 <+: p ∧ At (run t i A) (copies p n ++ z.2) (leaf z.1)
  have allMarks : ∀ i, ∃ z ∈ marks xs p, ∃ n, P z i n := by
    intro i
    obtain ⟨q,x,n,a,b⟩ := meets c e h i
    exact ⟨(x,q),marked (fin x) a,n,a,b⟩
  obtain ⟨z,i,j,n,a,lt,⟨f,u⟩,_,v⟩ := revisit _ P allMarks
  obtain ⟨m,g⟩ := delay c e f u (aligned c e lt u v)
  exact ⟨a,j+a-i,m,by omega,g⟩

end TLCA12.Offset.SpanTest.Tree
