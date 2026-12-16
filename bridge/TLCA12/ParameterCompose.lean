import TLCA12.ParameterRates

/-! The syntax allowance is additive at a binary node. An isolated
variable above order one cannot occur as an operand. -/
namespace TLCA12.Offset.Pattern.Parameter.Charge
open TLCA12.Cost FomegaCollapse Spine Scheme SpanTest Raw
variable {K V W : List Kind} {i j k : Kind} {s t : KSub K K} {D : List (Ty K)}

variable {v : KSub V K} {q : Args K j i}

private theorem combine {A B C : List (Ty K)} (a : A ⊆ C) (b : B ⊆ C) :
    A ++ B ⊆ C := by
  intro x e
  exact (List.mem_append.mp e).elim (fun p => a p) (fun p => b p)

theorem Fees.arr {a b : Ty V}
    (x : Fees s t a v (.nil : Args K .star .star))
    (y : Fees s t b v (.nil : Args K .star .star)) :
    Fees s t (.arr a b) v (.nil : Args K .star .star) := by
  obtain ⟨C,E,c,l,g⟩ := x
  obtain ⟨D,F,d,r,w⟩ := y
  refine ⟨C++D,E++F,combine c d,?_,?_⟩
  · rw [extra_low a (Nat.zero_le _)] at l
    rw [extra_low b (Nat.zero_le _)] at r
    rw [List.length_append,List.length_append,size]
    omega
  intro H z u p e args m
  cases m
  exact Forest.arr
    (g (fun _ h => z (List.mem_append_left _ h)) (fun _ h => u (List.mem_append_left _ h)) e .nil)
    (w (fun _ h => z (List.mem_append_right _ h)) (fun _ h => u (List.mem_append_right _ h)) e .nil)

theorem Fees.ap {a : Con V k} {f : Con V (.arr k i)}
    (h : Commute s t) (l : j.order ≤ 1) (b : k.order ≤ 1)
    (x : Fees s t f v (.push (a.sub v) q))
    (y : Fees s t a v (.nil : Args K k k)) :
    Fees s t (f.ap a) v q := by
  by_cases z : extra f = 0
  · obtain ⟨C,E,c,o,g⟩ := x
    obtain ⟨D,F,d,r,w⟩ := y
    refine ⟨C++D,E++F,combine c d,?_,?_⟩
    · rw [z] at o
      rw [extra_low a b] at r
      rw [List.length_append,List.length_append,size]
      omega
    intro H p u t' e args m
    have k' := w (fun _ v => p (List.mem_append_right _ v))
      (fun _ v => u (List.mem_append_right _ v)) e .nil
    exact g (fun _ v => p (List.mem_append_left _ v)) (fun _ v => u (List.mem_append_left _ v))
      e (.push (e.inputs.link a) k' m)
  · cases f with
    | var y' =>
      exact .high h y' a (fun m => z (extra_low _ m)) l
    | lam _ | ap _ _ => exact (z rfl).elim

end TLCA12.Offset.Pattern.Parameter.Charge
