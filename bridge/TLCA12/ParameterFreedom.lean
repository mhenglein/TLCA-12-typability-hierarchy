import TLCA12.ParameterQuintic

/-! The exponential to polynomial threshold depends on whether the
second action is constrained, even though its entire column is always charged. -/
namespace TLCA12.Offset.Pattern.Parameter.Motion
open TLCA12.Cost FomegaCollapse Spine Scheme SpanTest Mismatch Mismatch.Selector Compact
variable {V W Z K : List Kind} {i j k : Kind}
variable {a b h jn n m p q r u L : Nat}

theorem divide (u : 2 ≤ n) :
    ∃ h m, h+1 < 2^m ∧ 2^m ≤ 2*n ∧ h+1+m = n ∧ 0 < m := by
  have k : n-1 < 2^(n-1) := Nat.lt_two_pow_self
  obtain ⟨l,r⟩ := (Nat.log2_eq_iff (by omega : n-1 ≠ 0)).mp
    (rfl : (n-1).log2 = (n-1).log2)
  have y : (n-1).log2 < n-1 := by
    apply Nat.lt_of_not_ge
    intro a
    exact Nat.not_le_of_gt k (Nat.le_trans
      (Nat.pow_le_pow_right (by decide) (by omega : n-1 ≤ (n-1).log2)) l)
  refine ⟨n-((n-1).log2+1)-1,(n-1).log2+1,by omega,?_,by omega,Nat.succ_pos _⟩
  rw [Nat.pow_succ]
  omega

theorem allow (v : Raw.CostAt n r m) : Budget n r m := by
  obtain ⟨K,f,s,p,d,o,l,u,w⟩ := v
  refine ⟨K,f,s,KSub.identity,p,d,o,l,fun ⦃_⦄ _ z => z,?_,?_,w⟩
  · intro A
    rw [Con.sub_id,Con.sub_id]
    exact .refl _
  · rw [Con.sub_id]
    exact u

theorem polynomial (hn : 0 < n) : Budget n 2 (price n) := by
  by_cases v : 2 ≤ n
  · obtain ⟨h,m,r,l,e,p⟩ := divide v
    exact realize r l e p
  · apply allow
    apply (Charge.minimum hn (Nat.le_refl 2)).mpr
    obtain rfl : n = 1 := by omega
    decide

theorem threshold (hn : 0 < n) :
    (∀ r ≤ 1, ∀ m, Budget n r m → 2^n + 2^n ≤ m) ∧
    Budget n 2 (8192*(n+1)^5) ∧
    (∀ r ≤ 2, ∀ m, Raw.CostAt n r m ↔ 10*2^n + 5 ≤ m+n) ∧
    (∀ r ≥ 3, Raw.CostAt n r (400*n^2 + 605*n + 104)) :=
  ⟨fun _ hr _ => budget_lower hr hn,polynomial hn,(Third.growth hn).1,(Third.growth hn).2.2⟩

end TLCA12.Offset.Pattern.Parameter.Motion
