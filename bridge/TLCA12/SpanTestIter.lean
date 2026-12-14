import TLCA12.SpanTestAddress

/-! Powers of tree substitutions and the addresses they preserve. -/
namespace TLCA12.Offset.SpanTest.Tree

variable {X Y Z : Type}

abbrev Action (X : Type) := X → Tree X

def run (s : Action X) : Nat → Tree X → Tree X
  | 0,A => A
  | n+1,A => act s (run s n A)

def pow (s : Action X) (n : Nat) : Action X := fun x => run s n (leaf x)

variable {s t : Action X} {A B : Tree X} {p : List Bool}

theorem run.add (s : Action X) (m n : Nat) (A : Tree X) :
    run s (m+n) A = run s n (run s m A) := by
  induction n <;> simp_all [run]

theorem run.eq_act (s : Action X) (n : Nat) (A : Tree X) :
    run s n A = act (pow s n) A := by
  induction n with
  | zero => exact (act_id _).symm
  | succ n ih => rw [run,ih,act_act]; rfl

theorem run.mul (s : Action X) (m n : Nat) (A : Tree X) :
    run (pow s m) n A = run s (m*n) A := by
  induction n with
  | zero => simp [run]
  | succ n ih => rw [run,ih, Nat.mul_succ,run.add,← run.eq_act]

theorem run.mono (s : Action X) {m n : Nat} (e : m ≤ n) (A : Tree X) :
    (run s m A).nodes ≤ (run s n A).nodes := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le e
  rw [run.add,run.eq_act s k]
  exact monotone _ _

theorem At.runBoth (h : At A p B) (s : Action X) (n : Nat) :
    At (run s n A) p (run s n B) := by
  rw [run.eq_act,run.eq_act]
  exact h.sub _

def Comm (s t : Action X) := ∀ A, act t (act s A) = act s (act t A)

theorem Comm.symm (h : Comm s t) : Comm t s := fun A => (h A).symm

theorem Comm.step (h : Comm s t) (m : Nat) (A : Tree X) :
    act t (run s m A) = run s m (act t A) := by
  induction m with
  | zero => rfl
  | succ m ih => rw [run,run,h,ih]

theorem Comm.run (h : Comm s t) (m n : Nat) (A : Tree X) :
    run t n (run s m A) = run s m (run t n A) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Tree.run,ih,h.step]; rfl

theorem Comm.pow (h : Comm s t) (m n : Nat) : Comm (pow s m) (pow t n) := by
  intro A
  simp only [← run.eq_act,h.run m n A]

end TLCA12.Offset.SpanTest.Tree
