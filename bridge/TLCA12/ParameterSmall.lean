import TLCA12.ParameterBill

/-! A cubic upper bound for data plus a written derivation, versus
an exponential lower bound at orders zero and one. -/
namespace TLCA12.Offset.Pattern.Parameter.Compact
open TLCA12.Cost FomegaCollapse Scheme SpanTest Mismatch Mismatch.Selector
variable {V W : List Kind} {i j : Kind} {n : Nat}

theorem read_size (n : Nat) {f : Nat → Ty V} {m : Nat} (u : ∀ i, size (f i) ≤ m) :
    size ((lhs n).read f) ≤ (n+1)*m+n ∧
    size ((rhs n).read f) ≤ (n+2)*m+(n+1) := by
  induction n with
  | zero =>
    change size (f 0) ≤ 1*m+0 ∧ size (f 0) + size (f 0) + 1 ≤ 2*m+1
    have := u 0
    omega
  | succ n ih =>
    have := u (n+1)
    simp only [lhs,rhs,Form.read,size,Nat.succ_mul] at *
    omega

abbrev input (n : Nat) := ((lhs n).read (code n)).sub (tick n)
abbrev output (n : Nat) := ((rhs n).read (code n)).sub KSub.identity

theorem input_size (n : Nat) : size (input n) ≤ inputBound n := by
  rw [input,← read_sub]
  apply (read_size n _).1
  intro i
  unfold code
  rw [fill_sub]
  have h := fill_size (carry n (reg n)) i
  rw [tick_size] at h
  exact h

theorem output_size (n : Nat) : size (output n) ≤ outputBound n := by
  rw [output,Con.sub_id]
  exact (read_size n (fun i => fill_size (reg n) i)).2

theorem tick_three (n : Nat) : KSub.Fits 3 (tick n) := by
  intro j x _
  cases x with
  | top => exact (carry_ok (reg_ok _)).mono (by decide)
  | old y => cases y

theorem short_derivation (n : Nat) :
    ∃ p, Written 3 [input n] (.var 0) (output n) p ∧ p ≤ proofBound n := by
  have u : (input n).Fits 3 := (Form.read.ok (code_ok _) _).sub (tick_three _)
  have v : (output n).Fits 3 := (Form.read.ok (code_ok _) _).sub (fun ⦃_⦄ _ h => h)
  refine ⟨_,.conv (.var rfl u) (correct n) v,?_⟩
  change (Cost.kinds (Reg n) + 0 + (size (input n) + 0) + 1 + size (input n) + 1) +
    (Cost.kinds (Reg n) + 0 + (size (input n) + 0) + 1 + size (output n) + 1) ≤ _
  rw [header_size,proofBound]
  have a := input_size n
  have b := output_size n
  omega

theorem small (n : Nat) : Budget n 3 (dataBound n + proofBound n) := by
  obtain ⟨p,h,l⟩ := short_derivation n
  refine ⟨ctx n,code n,tick n,KSub.identity,p,?_,code_ok n,tick_three n,
    fun ⦃_⦄ _ q => q,?_,h,Nat.add_le_add (data_bound n) l⟩
  · intro j hj
    obtain rfl := List.mem_singleton.mp hj
    exact Nat.le_trans (bank_low _ (Nat.zero_le _)) (by decide)
  · intro Z
    rw [Con.sub_id,Con.sub_id]
    exact .refl _

theorem data_poly (n : Nat) : dataBound n = 40*n^2 + 59*n + 6 := by
  unfold dataBound image
  grind

theorem total_poly (n : Nat) :
    dataBound n + proofBound n = 24*n^3 + 252*n^2 + 305*n + 24 := by
  rw [data_poly]
  unfold proofBound inputBound outputBound image
  grind

theorem size_gap (hn : 0 < n) :
    (∀ r ≤ 1, ∀ m, Budget n r m → 2^n + 2^n ≤ m) ∧
    Budget n 3 (24*n^3 + 252*n^2 + 305*n + 24) :=
  ⟨fun _ hr _ h => budget_lower hr hn h,total_poly n ▸ small n⟩

end TLCA12.Offset.Pattern.Parameter.Compact
