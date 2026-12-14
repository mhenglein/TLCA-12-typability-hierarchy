import TLCA12.WalkCertRay

/-! Peng's value detects the accumulated number of arrows at the
initial vertex. A single finite order bounds the entire sequence. -/
namespace TLCA12.Offset.Pattern.WalkRay
open FomegaCollapse Scheme SpanTest Spine
variable {K : List Kind} {D : Nat → Nat} {r : Nat}

def Growth (D : Nat → Nat) (r : Nat) :=
  ∃ a b : Nat, ∀ n, total D n ≤ tower r (a+b*n)

theorem pile_value (A : Ty K) (k : Nat) : value (pile k A) = k + value A := by
  induction k with
  | zero => exact (Nat.zero_add _).symm
  | succ k ih =>
    change value (pile k A) + 1 = _
    omega

theorem pile_iter (s : KSub K K) (n k : Nat) (A : Ty K) :
    iterate s n (pile k A) = pile k (iterate s n A) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iterate_succ,ih,pile_sub,iterate_succ]

theorem count {A : Nat → Ty K} {s t : KSub K K} (c : Commute s t)
    (e : ∀ n, ((A n).sub s).Conv (pile (D n) ((A (n+1)).sub t))) (n i : Nat) :
    value (iterate s (i+n) (A 0)) =
      total D n + value (iterate t n (iterate s i (A n))) := by
  induction n generalizing i with
  | zero => exact (Nat.zero_add _).symm
  | succ n ih =>
    have step := e n
    rw [← pile_sub] at step
    have a := Graph.Observe.powers c step i n
    rw [pile_iter s,pile_iter t] at a
    rw [show i+(n+1) = i+1+n by omega,ih,value_conv a,pile_value,total,Nat.add_assoc]

theorem Realizes.growth (h : Realizes D r) : Growth D r := by
  obtain ⟨K,A,s,t,_,f,u,_,c,e⟩ := h
  obtain ⟨b,g⟩ := sub_bound s
  refine ⟨height (A 0),b,fun n => ?_⟩
  have a := count c e n 0
  rw [Nat.zero_add] at a
  have z := Nat.le_trans (value_le_tower (safe_of_fits (iterate_fits (f 0) u n)))
    (tower_mono r (iterate_height (A 0) g n))
  omega

theorem total_mono {m n : Nat} (h : m ≤ n) : total D m ≤ total D n := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => rw [total]; omega

theorem large {a b n : Nat} (h : a+b+1 ≤ n) (l : r ≤ n) :
    tower r (a+b*(n+1)) < tower n (n*n) := by
  have step : a+b*(n+1) < n*n := by
    rw [Nat.mul_succ]
    have u := Nat.mul_le_mul_right n (show b+1 ≤ n by omega)
    rw [Nat.succ_mul] at u
    omega
  apply Nat.lt_of_lt_of_le (tower_strict r step)
  generalize n*n = k
  clear step h
  induction l with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (Nat.le_of_lt Nat.lt_two_pow_self)

def diagonal (n : Nat) := tower n (n*n)

theorem Growth.eventually (h : Growth D r) :
    ∃ N, ∀ n ≥ N, D n < diagonal n := by
  obtain ⟨a,b,f⟩ := h
  refine ⟨a+b+r+1,fun n hn => ?_⟩
  have e := Nat.lt_of_le_of_lt (f (n+1)) (large (by omega) (by omega))
  rw [total] at e
  unfold diagonal
  omega

theorem no_diagonal (r : Nat) : ¬ (graph diagonal).Solution r := by
  intro h
  obtain ⟨N,g⟩ := (graph_iff.mp h).growth.eventually
  exact Nat.lt_irrefl _ (g N (Nat.le_refl _))

theorem no_judgements (r : Nat) : ¬Judgements diagonal r :=
  fun h => no_diagonal r (graph_iff.mpr (judgement.mp h))

end TLCA12.Offset.Pattern.WalkRay
