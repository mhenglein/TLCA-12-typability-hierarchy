import TLCA12.ParameterRibbon

/-! The ground solution with its exact header and image costs. -/
namespace TLCA12.Offset.Pattern.Parameter.Charge
open TLCA12.Cost FomegaCollapse Spine Scheme SpanTest Raw
variable {K V W : List Kind} {i j k : Kind} {s t : KSub K K} {D : List (Ty K)}
open Compact
variable {n r m p : Nat} {f : Nat → Ty K}

open TLCA12.Offset.Pattern

theorem wheel {d : Nat} (hd : 0 < d) (r : Nat) :
    ∃ (K : List Kind) (s : KSub K K) (A : Ty K), header K = d ∧
      images s (slots K) = 2*d+2 ∧ Bounded r K ∧ KSub.Fits r s ∧ A.Fits r ∧
      iterate s d A = .arr A A ∧ ∀ i < d, size (iterate s i A) = 1 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hd)
  let xs := List.range (k+1)
  let K := Pattern.env .star xs
  let a := name .star xs
  have mem (i : Nat) (hi : i < k+1) : i ∈ xs := List.mem_range.mpr hi
  have ok (i) (hi : i < k+1) : (a i).Fits r := name.ok (Nat.zero_le _) (mem i hi)
  let move (i : Nat) := if i < k then a (i+1) else Con.arr (a 0) (a 0)
  let s : KSub K K := put move xs
  have path (i : Nat) (h : i < k+1) : iterate s i (a 0) = a i := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [iterate_succ,ih (by omega)]
      exact (name.sub move (mem i (by omega))).trans (ite_eq_left (by omega))
  refine ⟨K,s,a 0, (ground_cost xs).trans List.length_range,?_,Pattern.env.ok xs (Nat.zero_le _),
    ?_,ok 0 hd,?_,?_⟩
  · apply end_cost
    · intro i l
      rw [show move i = _ from ite_eq_left l]
      exact name_cost (mem (i+1) (by omega))
    · have u : size (a 0) = 1 := name_cost (mem 0 hd)
      rw [show move k = _ from ite_eq_right (Nat.lt_irrefl _),size,u]
  · apply put.ok
    intro i
    unfold move
    split
    · exact ok _ (by omega)
    · exact ⟨ok 0 hd,ok 0 hd⟩
  · rw [iterate_succ,path k (by omega)]
    exact (name.sub move (mem k (by omega))).trans (ite_eq_right (Nat.lt_irrefl _))
  · intro i hi
    rw [path i hi]
    exact name_cost (mem i hi)

theorem exact_bill (n r : Nat) :
    ∃ (K : List Kind) (f : Nat → Ty K) (s : KSub K K) (p : Nat),
      Bill n r f s p ∧ total n f s p + n = 10*2^n + 5 := by
  have hd := Nat.pow_pos (by decide : 0 < 2) (n := n)
  obtain ⟨K,s,A,w,i,b,u,o,e,c⟩ := wheel hd r
  obtain ⟨f,y,z,v,l⟩ := short_wrap (n := n) (d := 1) u o
    (by rw [Nat.one_mul];exact e) (by rw [Nat.one_mul];exact c)
  have g : initial n f s = finalTy n f := v
  have a : size ((lhs n).read f) + 1 = 2 * 2^n := l 0 (by decide)
  have h : size (f 0) = 1 := z ▸ c 0 hd
  let p := line [finalTy n f] (.var 0) (finalTy n f)
  refine ⟨K,f,s,p,⟨b,y,u,?_⟩,?_⟩
  · rw [g]
    exact .var rfl (Form.read.ok y _)
  · have eq : p = header K + 2 * size ((rhs n).read f) + 2 := by
      simp only [p,finalTy,line,header,Tm.nodes,List.map_cons,List.map_nil,
        List.sum_cons,List.sum_nil]
      omega
    rw [total,data,w,i,eq,w,right_size,h]
    rw [left_size] at a ⊢
    omega

theorem minimum (hn : 0 < n) (hr : r ≤ 2) :
    Raw.CostAt n r m ↔ 10*2^n + 5 ≤ m + n := by
  refine ⟨cost_lower hn hr,?_⟩
  intro l
  obtain ⟨K,f,s,p,⟨d,o,b,y⟩,e⟩ := exact_bill n r
  refine ⟨K,f,s,p,d,o,b,y,?_⟩
  unfold total at e
  omega

end TLCA12.Offset.Pattern.Parameter.Charge
