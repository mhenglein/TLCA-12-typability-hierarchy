import TLCA12.ParameterSolo

/-! Pairwise distinct subtrees in the assumption itself. The index
counts from zero. Equality at two indices forces equal indices. -/
namespace TLCA12.Offset.Pattern.Parameter
open FomegaCollapse Spine Scheme SpanTest
variable {K : List Kind} {s t : KSub K K}

variable {n r : Nat} {f : Nat → Ty K}

theorem distinct_input (hn : 0 < n)
    (u : Ranked r [((lhs n).read f).sub s] (.var 0) ((rhs n).read f)) :
    ∃ g : Fin (2^n) → Ty K,
      (∀ i j, g i = g j → i = j) ∧
      ∀ i, Below (g i) n (nf (((lhs n).read f).sub s)) := by
  have c : Commute s KSub.identity := by
    intro A
    rw [Con.sub_id,Con.sub_id]
    exact .refl _
  let h := fun x => (f x).sub s
  have v : Pairs.Holds h s KSub.identity (lhs n) (rhs n) := by
    unfold h
    rw [Pairs.Holds,read_sub,read_sub]
    have a := from_use (f := f) (s := s) (t := KSub.identity) (r := r) hn
      (by rw [Con.sub_id]; exact u)
    exact (a.sub s).trans (c _).symm
  have a := unwrap (f := h) (n := n) (d := 1) c v
  rw [Nat.one_mul] at a
  refine ⟨diagonal s KSub.identity (h 0) (2^n),?_,?_⟩
  · intro i j e
    rcases Nat.lt_trichotomy i.val j.val with l|l|l
    · exact False.elim (no_merge c (a.gain c) i j l e)
    · exact Fin.ext l
    · exact False.elim (no_merge c (a.gain c) j i l e.symm)
  · intro i
    have w := subtrees (f := h) (s := s) (t := KSub.identity) (n := n) (d := 1) c v
      0 (2^n) (by rw [Nat.one_mul]; omega) i.val i.isLt
    have id (A : Ty K) (d : Nat) : iterate KSub.identity d A = A := by
      induction d with
      | zero => rfl
      | succ d ih => rw [iterate_succ,Con.sub_id,ih]
    rw [Nat.one_mul,Nat.zero_add] at w
    change Below _ n (nf (iterate KSub.identity (2^n) ((lhs n).read h))) at w
    rw [id] at w
    rw [← read_sub]
    exact w

namespace Arity

/-- These exponential normalization costs are attained as lower
bounds on a nonempty family even with one arity-limited entry. -/
theorem solo_example (n : Nat) :
    ∃ (i : Kind) (f : Nat → Ty [i]) (s : KSub [i] [i]), Allowed i ∧
      Bounded (n+2) [i] ∧ (∀ x, (f x).Fits (n+2)) ∧ KSub.Fits (n+2) s ∧
      Ranked (n+2) [((lhs (n+1)).read f).sub s] (.var 0) ((rhs (n+1)).read f) ∧
      ∃ g : Fin (2^(n+1)) → Ty [i],
        (∀ a b, g a = g b → a = b) ∧
        ∀ a, Below (g a) (n+1) (nf (((lhs (n+1)).read f).sub s)) := by
  have examples (k : Nat) : Solo (k+1) k := by
    induction k with
    | zero => exact solo_zero _
    | succ k ih => exact ih.next (Nat.succ_pos _)
  obtain ⟨i,q,v⟩ := examples (n+1)
  obtain ⟨f,s,d,o,h,u⟩ := v.use
  exact ⟨i,f,s,q,d,o,h,u,distinct_input (Nat.succ_pos _) u⟩

end Arity

end TLCA12.Offset.Pattern.Parameter
