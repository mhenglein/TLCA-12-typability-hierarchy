import TLCA12.ParameterSymbols

/-! A cycle attains the two sharp symbol bounds simultaneously.
No atom wraps until the final step. -/
namespace TLCA12.Offset.Pattern.Parameter.Raw
open TLCA12.Cost FomegaCollapse Spine Scheme SpanTest
variable {K V W : List Kind} {i j k : Kind} {s t : KSub K K} {D : List (Ty K)}

variable {n r d : Nat} {f : Nat → Ty K}

def fillSize (n : Nat) (f : Nat → Ty K) :=
  ((List.range (n+1)).map (fun i => size (f i))).sum

theorem left_size (n : Nat) (f : Nat → Ty K) :
    size ((lhs n).read f) = fillSize n f + n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [lhs,Form.read,size,ih]
    unfold fillSize
    rw [@List.range_succ (n+1),List.map_append,List.sum_append]
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
    omega

theorem right_size (n : Nat) (f : Nat → Ty K) :
    size ((rhs n).read f) = size ((lhs n).read f) + size (f 0) + 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [lhs,rhs,Form.read,size,ih]
    omega

theorem short_wrap {A : Ty K} (fs : KSub.Fits r s) (ok : A.Fits r)
    (u : iterate s (d * 2^n) A = .arr A A)
    (unit : ∀ p < d * 2^n, size (iterate s p A) = 1) :
    ∃ f : Nat → Ty K, (∀ i, (f i).Fits r) ∧ f 0 = A ∧
      iterate s d ((lhs n).read f) = (rhs n).read f ∧
      ∀ p < d, size (iterate s p ((lhs n).read f)) + 1 = 2 * 2^n := by
  induction n generalizing d with
  | zero =>
    rw [Nat.pow_zero,Nat.mul_one] at u unit
    refine ⟨fun _ => A,fun _ => ok,rfl,u,?_⟩
    intro p l
    change size (iterate s p A) + 1 = _
    rw [unit _ l]
  | succ n ih =>
    rw [Nat.pow_succ',← Nat.mul_assoc,Nat.mul_two] at u unit
    obtain ⟨f,w,z,e,c⟩ := ih u unit
    let M := iterate s d ((lhs n).read f)
    let g := fun i => if i = n+1 then M else f i
    have h := reads (n := n) (f := g) (g := f) (fun i p => ite_eq_right (by omega))
    have m : g (n+1) = M := ite_eq_left rfl
    refine ⟨g,?_,?_,?_,?_⟩
    · intro i
      dsimp only [g]
      split
      · exact iterate_fits (Form.read.ok w _) fs _
      · exact w i
    · exact (show g 0 = f 0 from ite_eq_right (by omega)).trans z
    · simp only [lhs,rhs,Form.read,h.1,h.2,m,Graph.Observe.arr,M,iter_add,e]
    · intro p l
      simp only [lhs,Form.read,h.1,m,M,Graph.Observe.arr,iter_add,size,Nat.pow_succ]
      have := c p (by omega)
      have := c (d+p) (by omega)
      omega

theorem stride (hd : 0 < d) (r : Nat) :
    ∃ (K : List Kind) (s : KSub K K) (A : Ty K), K.length = d ∧
      Bounded r K ∧ KSub.Fits r s ∧ A.Fits r ∧
      iterate s d A = .arr A A ∧ ∀ i < d, size (iterate s i A) = 1 := by
  let xs := List.range d
  let K := TLCA12.Offset.Pattern.env .star xs
  let a := TLCA12.Offset.Pattern.name .star xs
  have ok (i) (hi : i < d) : (a i).Fits r :=
    TLCA12.Offset.Pattern.name.ok (Nat.zero_le _) (List.mem_range.mpr hi)
  let move (i : Nat) := if i+1 < d then a (i+1) else Con.arr (a 0) (a 0)
  let s : KSub K K := TLCA12.Offset.Pattern.put move xs
  have step (i) (h : i < d) : (a i).sub s = move i :=
    TLCA12.Offset.Pattern.name.sub move (List.mem_range.mpr h)
  have path (i) (h : i < d) : iterate s i (a 0) = a i := by
    induction i with
    | zero => rfl
    | succ i ih => rw [iterate_succ,ih (by omega),step _ (by omega),show move i = _ from ite_eq_left h]
  refine ⟨K,s,a 0,?_,TLCA12.Offset.Pattern.env.ok xs (Nat.zero_le _),?_,ok 0 hd,?_,?_⟩
  · simp only [K,TLCA12.Offset.Pattern.env,xs,List.length_map,List.length_range]
  · apply TLCA12.Offset.Pattern.put.ok
    intro i
    unfold move
    split
    · exact ok _ ‹_›
    · exact ⟨ok 0 hd,ok 0 hd⟩
  · have u := path (d-1) (by omega)
    have p := (congrArg (Con.sub s) u).trans (step (d-1) (by omega))
    rw [← iterate_succ, Nat.sub_add_cancel hd] at p
    exact p.trans (ite_eq_right (by omega))
  · intro i h
    rw [path i h]
    have u : i ∈ xs := List.mem_range.mpr h
    change size (TLCA12.Offset.Pattern.name .star xs i) = 1
    suffices ∀ ys : List Nat, i ∈ ys → size (TLCA12.Offset.Pattern.name .star ys i) = 1 from
      this xs u
    intro ys v
    induction ys with
    | nil => cases v
    | cons y ys ih =>
      rw [TLCA12.Offset.Pattern.name]
      split
      · rfl
      · rename_i z
        erw [Compact.size_ren]
        exact ih ((List.mem_cons.mp v).resolve_left (Ne.symm z))

end TLCA12.Offset.Pattern.Parameter.Raw
