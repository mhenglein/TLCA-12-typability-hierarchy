import Init

/-! First-order types. A bound occurrence is a de Bruijn index.
Only the free leaves participate in the substitution algebra. -/
namespace TLCA12.Offset.SpanTest

inductive Tree (X : Type) where
  | leaf : X → Tree X
  | idx : Nat → Tree X
  | arr : Tree X → Tree X → Tree X
  | all : Tree X → Tree X

namespace Tree

variable {X Y Z : Type}

def act (s : X → Tree Y) : Tree X → Tree Y
  | leaf x => s x
  | idx n => idx n
  | arr A B => arr (act s A) (act s B)
  | all A => all (act s A)

theorem act_id (A : Tree X) : act leaf A = A := by
  induction A <;> simp_all [act]

theorem act_act (s : X → Tree Y) (t : Y → Tree Z) (A : Tree X) :
    act t (act s A) = act (fun x => act t (s x)) A := by
  induction A <;> simp_all [act]

def Closed : Nat → Tree X → Prop
  | _, leaf _ => True
  | n, idx k => k < n
  | n, arr A B => Closed n A ∧ Closed n B
  | n, all A => Closed (n+1) A

theorem Closed.weaken {A : Tree X} {i j : Nat} (h : Closed i A) (e : i ≤ j) : Closed j A := by
  induction A generalizing i j with
  | leaf => trivial
  | idx => exact Nat.lt_of_lt_of_le h e
  | arr _ _ a b => exact ⟨a h.1 e,b h.2 e⟩
  | all _ a => exact a h (Nat.succ_le_succ e)

theorem closed_act {s : X → Tree Y} (h : ∀ x, Closed 0 (s x)) (A : Tree X) (i : Nat) :
    Closed i (act s A) ↔ Closed i A := by
  induction A generalizing i with
  | leaf x => exact ⟨fun _ => trivial,fun _ => (h x).weaken (Nat.zero_le _)⟩
  | idx => exact Iff.rfl
  | arr _ _ a b => exact and_congr (a _) (b _)
  | all _ a => exact a _

def nodes : Tree X → Nat
  | leaf _ | idx _ => 1
  | arr A B => nodes A + nodes B + 1
  | all A => nodes A + 1

theorem positive (A : Tree X) : 0 < A.nodes := by
  cases A <;> exact Nat.succ_pos _

theorem monotone (s : X → Tree Y) (A : Tree X) : A.nodes ≤ (act s A).nodes := by
  induction A with
  | leaf => exact positive _
  | idx => exact Nat.le_refl _
  | arr _ _ a b => exact Nat.succ_le_succ (Nat.add_le_add a b)
  | all _ a => exact Nat.succ_le_succ a

end Tree
end TLCA12.Offset.SpanTest
