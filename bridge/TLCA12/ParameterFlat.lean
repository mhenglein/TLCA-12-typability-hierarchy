import TLCA12.ParameterBare

/-! At minimum size both halves are at their respective minima.
The two intervals then concatenate, giving exactly the unit orbit. -/
namespace TLCA12.Offset.Pattern.Parameter.Charge
open TLCA12.Cost FomegaCollapse Spine Scheme SpanTest Raw
variable {K V W : List Kind} {i j k : Kind} {s t : KSub K K} {D : List (Ty K)}
open Compact
variable {n r m p : Nat} {f : Nat → Ty K}
variable {d e : Nat}

theorem Bare.flat (u : Bare s f n e) :
    (∀ a < e, mass s f n a = 2*2^n) ↔
      ∀ a < e*2^n, size (iterate s a (f 0)) = 1 := by
  induction n generalizing e with
  | zero =>
    simp only [Nat.pow_zero,Nat.mul_one]
    change (∀ a < e, size (iterate s a (f 0)) + 1 = 2) ↔ _
    exact ⟨fun a i p => Nat.succ.inj (a i p),fun a i p => congrArg Nat.succ (a i p)⟩
  | succ n ih =>
    rw [show e*2^(n+1) = (e+e)*2^n by rw [Nat.pow_succ',← Nat.mul_assoc,Nat.mul_two],
        ← ih u.down.1,Nat.pow_succ]
    constructor
    · intro g a h
      have halves (p : Nat) (l : p < e) :
          mass s f n p = 2*2^n ∧ mass s f n (e+p) = 2*2^n := by
        have z := g p l
        rw [u.sum] at z
        have b := u.down.1.min p
        have c := u.down.1.min (e+p)
        omega
      by_cases r : a < e
      · exact (halves a r).1
      · have v := (halves (a-e) (by omega)).2
        rwa [Nat.add_sub_of_le (by omega)] at v
    · intro g a h
      rw [u.sum,g a (by omega),g (e+a) (by omega)]
      omega

theorem Bare.single (u : Bare s f n 1) :
    size ((lhs n).read f) + 1 = 2*2^n ↔
      ∀ a < 2^n, size (iterate s a (f 0)) = 1 := by
  have v := u.flat
  rw [Nat.one_mul] at v
  exact ⟨fun h => v.mp (fun a l => by
    have e : a = 0 := by omega
    subst a
    exact h),fun w => v.mpr w 0 (by decide)⟩

def orbit (s : KSub K K) (A : Ty K) (d : Nat) :=
  (List.range d).map (fun i => iterate s i A)

variable {A : Ty K}

theorem separates (w : iterate s d A = .arr A A) (u : ∀ i < d, size (iterate s i A) = 1)
    (i j : Nat) (l : i < j) (r : j < d) : iterate s i A ≠ iterate s j A := by
  intro h
  have e := congrArg (iterate s (d-j)) h
  rw [iter_add,iter_add,Nat.add_sub_of_le (by omega : j ≤ d),w] at e
  have z := u (i+(d-j)) (by omega)
  rw [e,size] at z
  have := leaves_pos A
  have := leaves_cost A
  omega

theorem no_repeat (w : iterate s d A = .arr A A) (u : ∀ i < d, size (iterate s i A) = 1) :
    (orbit s A d).Nodup := by
  apply List.pairwise_map.mpr
  apply List.Pairwise.imp_of_mem _ List.pairwise_lt_range
  intro i j _ r l
  exact separates w u i j l (List.mem_range.mp r)

end TLCA12.Offset.Pattern.Parameter.Charge
