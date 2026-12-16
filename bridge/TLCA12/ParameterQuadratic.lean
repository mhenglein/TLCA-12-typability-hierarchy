import TLCA12.ParameterLength

/-! A quadratic certificate on one binary-address parameter. -/
namespace TLCA12.Offset.Pattern.Parameter.Linear
open TLCA12.Cost FomegaCollapse Scheme SpanTest Mismatch Mismatch.Selector Compact Arity
variable {V W : List Kind} {i j : Kind} {n r : Nat}

def data (n : Nat) := 6*n + 1 + (imageCost n + 1) + (n+1)*(1 + 32*n)
def source (n : Nat) := (n+1)*(imageCost n + 32*n) + n
def lines (n : Nat) := 2*(6*n+1) + 3*source n + outputBound n + 4

abbrev initial (n : Nat) := ((lhs n).read (Compact.code n)).sub (shift n)
abbrev finalTy (n : Nat) := (rhs n).read (Compact.code n)

theorem data_size (n : Nat) : dataSize n (Compact.code n) (shift n) KSub.identity ≤ data n := by
  have b := sum_bound (List.range (n+1)) (fun i => size (Compact.code n i)) (1+32*n)
    (fun i => fill_size (reg n) i)
  rw [List.length_range] at b
  have z : (ctx n |>.map Cost.kinds).sum = 6*n+1 := (Nat.add_zero _).trans (header_size n)
  have q : ((slots (ctx n)).map (fun x => size (shift n x.2) +
      size (KSub.identity x.2))).sum = size (shift n .top) + 1 := Nat.add_zero _
  unfold dataSize data
  rw [z,q]
  have := shift_size n
  omega

theorem initial_size (n : Nat) : size (initial n) ≤ source n := by
  rw [initial,← read_sub]
  apply (read_size n _).1
  intro i
  unfold Compact.code
  rw [fill_sub]
  exact Nat.le_trans (fill_size ((reg n).sub (shift n)) i)
    (Nat.add_le_add_right (shift_size n) _)

theorem proof_size (n : Nat) :
    ∃ p, Written 3 [initial n] (.var 0) (finalTy n) p ∧ p ≤ lines n := by
  refine ⟨_,.conv (.var rfl (input_ok n)) (correct n) (Form.read.ok (code_ok n) _),?_⟩
  change (Cost.kinds (Reg n) + 0 + (size (initial n) + 0) + 1 + size (initial n) + 1) +
    (Cost.kinds (Reg n) + 0 + (size (initial n) + 0) + 1 + size (finalTy n) + 1) ≤ _
  rw [header_size,lines]
  have a := initial_size n
  have b : size (finalTy n) ≤ outputBound n := (read_size n (fun i => fill_size (reg n) i)).2
  omega

def BinaryCost (n r m : Nat) :=
  ∃ (f : Nat → Ty (ctx n)) (s : KSub (ctx n) (ctx n)) (p : Nat),
    Bounded r (ctx n) ∧ (∀ i, (f i).Fits r) ∧ KSub.Fits r s ∧
    Written r [((lhs n).read f).sub s] (.var 0) ((rhs n).read f) p ∧
    dataSize n f s KSub.identity + p ≤ m

theorem BinaryCost.forget {m : Nat} (e : BinaryCost n r m) : Raw.CostAt n r m :=
  ⟨ctx n,e⟩

theorem data_poly (n : Nat) : data n = 32*n^2 + 119*n + 26 := by
  unfold data imageCost
  grind

theorem total_poly (n : Nat) : data n + lines n = 400*n^2 + 605*n + 104 := by
  unfold lines source outputBound data imageCost
  grind

theorem quadratic (n : Nat) : BinaryCost n 3 (400*n^2 + 605*n + 104) := by
  rw [← total_poly]
  obtain ⟨p,y,l⟩ := proof_size n
  refine ⟨Compact.code n,shift n,p,?_,code_ok n,shift_three n,y,
    Nat.add_le_add (data_size n) l⟩
  intro j hj
  obtain rfl := List.mem_singleton.mp hj
  exact Nat.le_trans (bank_low _ (Nat.zero_le _)) (by decide)

theorem separation (h : 0 < n) :
    (∀ r ≤ 2, ∀ m, Raw.CostAt n r m → 6 * 2^n + 3 ≤ m + n) ∧
    Raw.CostAt n 3 (400*n^2 + 605*n + 104) :=
  ⟨fun _ l _ u => Raw.cost_lower h l u,(quadratic n).forget⟩

end TLCA12.Offset.Pattern.Parameter.Linear
