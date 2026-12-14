import TLCA12.SpanTestTree

/-! Fixed addresses distinguish occurrences even when two subtrees coincide. -/
namespace TLCA12.Offset.SpanTest.Tree

variable {X Y Z : Type}

inductive At : Tree X → List Bool → Tree X → Prop
  | root {A} : At A [] A
  | left {A B C p} : At A p C → At (arr A B) (false :: p) C
  | right {A B C p} : At B p C → At (arr A B) (true :: p) C
  | under {A C p} : At A p C → At (all A) (false :: p) C

namespace At
variable {A B C : Tree X} {p q : List Bool}

theorem sub (h : At A p B) (s : X → Tree Y) : At (act s A) p (act s B) := by
  induction h with
  | root => exact .root
  | left _ ih => exact .left ih
  | right _ ih => exact .right ih
  | under _ ih => exact .under ih

theorem boundNodes (h : At A p B) : B.nodes + p.length ≤ A.nodes := by
  induction h <;> simp only [nodes,List.length_cons,List.length_nil] <;> omega

theorem strict (h : At A p B) (u : p ≠ []) : B.nodes < A.nodes := by
  have a := h.boundNodes
  have b : 0 < p.length := by cases p <;> simp_all
  omega

theorem join (h : At A p B) (k : At B q C) : At A (p ++ q) C := by
  induction h with
  | root => exact k
  | left _ ih => exact .left (ih k)
  | right _ ih => exact .right (ih k)
  | under _ ih => exact .under (ih k)

theorem drop (h : At A p B) (k : At A (p ++ q) C) : At B q C := by
  induction h with
  | root => exact k
  | left _ ih | right _ ih | under _ ih => cases k; exact ih (by assumption)

theorem unique (h : At A p B) (k : At A p C) : B = C := by
  have a := h.drop (q := []) (by simpa using k)
  cases a
  rfl

theorem split (h : At A (p ++ q) B) : ∃ D, At A p D ∧ At D q B := by
  induction p generalizing A with
  | nil => exact ⟨A,.root,h⟩
  | cons a p ih =>
    cases h with
    | left h => obtain ⟨D,r,s⟩ := ih h; exact ⟨D,.left r,s⟩
    | right h => obtain ⟨D,r,s⟩ := ih h; exact ⟨D,.right r,s⟩
    | under h => obtain ⟨D,r,s⟩ := ih h; exact ⟨D,.under r,s⟩

end At

end TLCA12.Offset.SpanTest.Tree
