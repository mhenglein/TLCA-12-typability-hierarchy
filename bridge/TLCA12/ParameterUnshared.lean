import TLCA12.ParameterExact

/-! Full unshared certificates. Keep the identity column in the
ledger even though it takes no part in the computation. -/
namespace TLCA12.Offset.Pattern.Parameter.Raw
open TLCA12.Cost FomegaCollapse Spine Scheme SpanTest
variable {K V W : List Kind} {i j k : Kind} {s t : KSub K K} {D : List (Ty K)}

open Compact
variable {n r m : Nat}

def CostAt (n r m : Nat) :=
  ∃ (K : List Kind) (f : Nat → Ty K) (s : KSub K K) (p : Nat),
    Bounded r K ∧ (∀ i, (f i).Fits r) ∧ KSub.Fits r s ∧
    Written r [((lhs n).read f).sub s] (.var 0) ((rhs n).read f) p ∧
    dataSize n f s KSub.identity + p ≤ m

theorem last {A B : Ty K} (h : Written r [A] (.var 0) B m) :
    size A + size B + 2 ≤ m := by
  cases h <;> simp only [line,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Tm.nodes] <;>
    omega

theorem cost_lower (hn : 0 < n) (hr : r ≤ 2) (u : CostAt n r m) :
    6 * 2^n + 3 ≤ m + n := by
  obtain ⟨K,f,s,p,b,o,h,y,e⟩ := u
  have w : Request n r f s := ⟨b,o,h,writable.mpr ⟨p,y⟩⟩
  obtain ⟨a,_,i,j⟩ := lower hn hr w
  have z := last y
  unfold fillSize at a
  unfold dataSize at e
  omega

theorem cubic (n : Nat) : CostAt n 3 (24*n^3 + 252*n^2 + 305*n + 24) := by
  rw [← total_poly]
  obtain ⟨p,h,e⟩ := short_derivation n
  rw [output,Con.sub_id] at h
  refine ⟨ctx n,Compact.code n,tick n,p,?_,code_ok n,tick_three n,h,Nat.add_le_add (data_bound n) e⟩
  intro j hj
  obtain rfl := List.mem_singleton.mp hj
  exact Nat.le_trans (bank_low _ (Nat.zero_le _)) (by decide)

theorem gap (hn : 0 < n) :
    (∀ r ≤ 2, ∀ m, CostAt n r m → 6 * 2^n + 3 ≤ m + n) ∧
    CostAt n 3 (24*n^3 + 252*n^2 + 305*n + 24) :=
  ⟨fun _ hr _ h => cost_lower hn hr h,cubic n⟩

end TLCA12.Offset.Pattern.Parameter.Raw
