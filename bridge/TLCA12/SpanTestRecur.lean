import TLCA12.SpanTestVisit

/-! Follow one repeated address, then align two visits to the same leaf. -/
namespace TLCA12.Offset.SpanTest.Tree

variable {X Y Z : Type}

variable {s t : Action X} {A B : Tree X} {p : Path}

theorem descend (c : Comm s t) (e : At (act s A) p (act t A)) (i n : Nat) :
    At (run s n (run t i A)) (copies p n) (run t (i+n) A) := by
  induction n with
  | zero => exact .root
  | succ n ih =>
    have b := ih.sub s
    have d := e.runBoth t (i+n)
    rw [← c.symm.step,show run t (i+n) (act t A) = run t (i+n+1) A by
      rw [Nat.add_comm (i+n),run.add t 1]; rfl] at d
    rw [show copies p (n+1) = copies p n ++ p by rw [copies.add]; simp [copies]]
    exact b.join d

theorem meets (c : Comm s t) (e : At (act s A) p (act t A)) (h : p ≠ [])
    (i : Nat) : ∃ q x n, q <+: p ∧ At (run t i A) (copies p n ++ q) (leaf x) := by
  have a := descend c e i (run t i A).nodes
  rw [run.eq_act s] at a
  obtain ⟨r,x,f,g⟩ := through a (copies.long h _)
  obtain ⟨n,q,b,rfl⟩ := copies.decompose f
  exact ⟨q,x,n,b,g⟩

theorem aligned (c : Comm s t) (e : At (act s A) p (act t A))
    {i j n a : Nat} {x : X} {q : Path} (lt : i < j)
    (u : At (run t i A) (copies p n ++ q) (leaf x))
    (v : At (run t j A) (copies p (n+a) ++ q) (leaf x)) :
    run s a (leaf x) = run t (j+a-i) (leaf x) := by
  have d := descend c e j a
  have f := v.runBoth s a
  rw [Nat.add_comm n,copies.add,List.append_assoc] at f
  have b := u.runBoth t (j+a-i)
  rw [← run.add,show i+(j+a-i) = j+a by omega] at b
  exact (d.drop f).unique b

end TLCA12.Offset.SpanTest.Tree
