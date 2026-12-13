import TLCA12.CyclicTest

/-! A chain with an equal-word loop at its first vertex. No smaller
uniform number of synchronous updates suffices, even on one letter. -/
namespace TLCA12.Offset.Cyclic
open Scheme Dual

def chain (n : Nat) : Diagram (Fin (n+1)) (Fin (n+1)) Unit where
  slots v := [v]
  src e := ⟨e.val - 1, by omega⟩
  give e := if e.val = 0 then [()] else []
  take _ := [()]

theorem chain_alignment (n : Nat) (D : Alphabet Unit) : Schedulable D (chain n) := by
  refine ⟨fun v => List.replicate (v.val+1) (),?_⟩
  intro v e he
  have eq : e = v := List.mem_singleton.mp he
  subst e
  refine ⟨List.replicate v.val (),[],?_,?_⟩
  · change Same D (List.replicate (v.val+1) ()) _
    rw [List.replicate_succ]
    exact .refl _
  · simp only [chain,List.append_nil]
    by_cases zero : v.val = 0
    · simp [zero,Same.refl]
    · rw [ite_eq_right zero, List.nil_append, Nat.sub_add_cancel (by omega)]
      exact .refl _

private theorem chain_len (n k : Nat) (v : Fin (n+1)) :
    (scan () () (chain n) k v).length = min k (v.val+1) := by
  induction k generalizing v with
  | zero => simp [scan]
  | succ k ih =>
    have eq : scan () () (chain n) (k+1) v = block () () (chain n) (scan () () (chain n) k) v := by
      simp [scan,update,chain]
    rw [eq, block, List.length_append, List.length_drop, ih]
    simp only [chain]
    split <;> simp [watch] <;> omega

theorem sharp (n k : Nat) (short : k ≤ n) :
    ¬ Valid () () (chain n) (scan () () (chain n) k) := by
  let v : Fin (n+1) := ⟨n,by omega⟩
  intro ok
  have le := (ok v v List.mem_cons_self).2.length_le
  rw [block,List.length_append,List.length_drop,chain_len,chain_len] at le
  by_cases zero : n = 0
  · simp [v,chain,watch,zero] at le
    omega
  · simp [v,chain,watch,zero] at le
    omega

end TLCA12.Offset.Cyclic
