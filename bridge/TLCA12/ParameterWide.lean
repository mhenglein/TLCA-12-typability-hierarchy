import TLCA12.ParameterArityCost

/-! Matching quadratic growth for one parameter taking n selectors.
The lower bound allows both actions to move and any internal order. -/
namespace TLCA12.Offset.Pattern.Parameter.Linear
open TLCA12.Cost FomegaCollapse Scheme SpanTest Mismatch Mismatch.Selector Compact Arity
variable {V W : List Kind} {i j : Kind} {n r : Nat}

variable {s t : KSub V V} {f : Nat → Ty V} {k m : Nat}

def Wide (V : List Kind) (k : Nat) := ∀ ⦃j⦄ (_ : KVar V j), k ≤ args j

theorem hole_size (g : Wide V k) (h : Commute s t)
    (v : Pairs.Holds f s t (lhs n) (rhs n)) (i : Nat) (l : i ≤ n) :
    2*k+1 ≤ size (f i) := by
  have c : Controls s t k 0 := fun ⦃_⦄ x => .inr (g x)
  rcases charge (f i) c with ⟨e,_⟩|w
  · exact (sensitive h v i l (e ▸ Con.Conv.refl _)).elim
  · exact w

theorem lots (g : Wide V k) (h : Commute s t) (v : Pairs.Holds f s t (lhs n) (rhs n)) :
    (n+1)*(2*k+1) ≤ Raw.fillSize n f := by
  have step (d : Nat) (l : d ≤ n) : (d+1)*(2*k+1) ≤ Raw.fillSize d f := by
    induction d with
    | zero => rw [Nat.one_mul];exact hole_size g h v 0 l
    | succ d ih =>
      have u := ih (by omega)
      have w := hole_size g h v (d+1) l
      unfold Raw.fillSize at *
      rw [@List.range_succ (d+1),List.map_append,List.sum_append,Nat.succ_mul]
      exact Nat.add_le_add u w
  exact step n (Nat.le_refl _)

theorem shift_left (h : Commute s t) (v : Pairs.Holds f s t (lhs n) (rhs n)) :
    Pairs.Holds (fun i => (f i).sub s) s t (lhs n) (rhs n) := by
  rw [Pairs.Holds,read_sub,read_sub]
  exact (Con.Conv.sub v s).trans (h _).symm

theorem shift_right (h : Commute s t) (v : Pairs.Holds f s t (lhs n) (rhs n)) :
    Pairs.Holds (fun i => (f i).sub t) s t (lhs n) (rhs n) := by
  rw [Pairs.Holds,read_sub,read_sub]
  exact (h _).symm.trans (Con.Conv.sub v t)

theorem cost (g : Wide V k) (h : Commute s t) (hn : 0 < n)
    (p : Written r [((lhs n).read f).sub s] (.var 0) (((rhs n).read f).sub t) m) :
    (3*n+4)*(2*k+1)+2*n+3 ≤ dataSize n f s t + m := by
  have v := from_use (f := f) (s := s) (t := t) (r := r) hn (writable.mpr ⟨_,p⟩)
  have u := Raw.last p
  rw [← read_sub,← read_sub,Raw.right_size,Raw.left_size,Raw.left_size] at u
  have b := lots g h v
  have c := lots g h (shift_left h v)
  have a := lots g h (shift_right h v)
  have z := hole_size g h (shift_right h v) 0 (Nat.zero_le _)
  have e : (3*n+4)*(2*k+1) = 3*((n+1)*(2*k+1)) + (2*k+1) := by grind
  unfold Raw.fillSize at b c a u
  unfold dataSize
  omega

theorem reg_args (n : Nat) : args (Reg n) = n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg Nat.succ ih

theorem binary_lower (hn : 0 < n) (p : BinaryCost n r m) :
    (3*n+4)*(2*n+1)+2*n+3 ≤ m := by
  obtain ⟨f,s,a,_,_,_,v,l⟩ := p
  apply Nat.le_trans _ l
  apply cost _ _ hn
  · rw [Con.sub_id];exact v
  · intro i x
    cases x with
    | top => exact Nat.le_of_eq (reg_args n).symm
    | old x => cases x
  · intro Z
    rw [Con.sub_id,Con.sub_id]
    exact .refl _

theorem binary_rate (hn : 0 < n) :
    (∀ r m, BinaryCost n r m → (3*n+4)*(2*n+1)+2*n+3 ≤ m) ∧
    BinaryCost n 3 (400*n^2 + 605*n + 104) :=
  ⟨fun _ _ p => binary_lower hn p,quadratic n⟩

end TLCA12.Offset.Pattern.Parameter.Linear
