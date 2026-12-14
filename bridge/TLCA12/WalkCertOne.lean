import TLCA12.WalkCertShared
import TLCA12.WalkCertResponse
import TLCA12.WalkCertLevels

/-! On this family, order one buys no more than order zero. The
observation has no final action after the iterated substitution. -/
namespace TLCA12.Offset.Pattern.WalkRay
open FomegaCollapse Spine Scheme SpanTest
namespace Response
variable {K V : List Kind} {k : Kind} {s : KSub K K}

def env (s : KSub K K) (n : Nat) : Assignment K :=
  fun ⦃_⦄ x => eval (iterate s n (.var x)) (zeros K)

theorem observe (s : KSub K K) (n : Nat) (A : Con K k) :
    eval (iterate s n A) (zeros K) = eval A (env s n) := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih =>
    rw [iterate_succ,← iterate_sub,ih]
    apply eval_sub
    intro i x
    rw [← ih]
    exact congrArg (fun B => eval B (zeros K)) (iterate_sub s n (.var x))

theorem compose (s : KSub K K) (n m : Nat) (A : Con K k) :
    eval (iterate s (n+m) A) (zeros K) = eval (iterate s n A) (env s m) := by
  rw [Nat.add_comm,← iterate_add,observe]

def Ready (s : KSub K K) (x : KVar K k) (i : Nat) :=
  ∃ d, ∀ q ≥ d, (close q).lift k (env s (i+1) x) (env s i x) (env s i x)

theorem later (s : KSub K K) (x : KVar K k) (l : k.order ≤ 1) :
    ∃ N, ∀ i ≥ N, Ready s x i := by
  by_cases all : ∀ n, Flat k (env s n x)
  · exact ⟨0,fun i _ => ⟨_,fun _ g => flat_close (all (i+1)) (all i) g⟩⟩
  obtain ⟨N,h⟩ := Classical.not_forall.mp all
  have fixed (i : Nat) (e : N ≤ i) : env s i x = env s N x := by
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le e
    unfold env
    rw [compose]
    exact (stable _ l h _).symm
  refine ⟨N,fun i e => ⟨0,fun q _ => ?_⟩⟩
  rw [fixed (i+1) (by omega),fixed i e]
  exact (close q).eval (iterate s N (.var x)) (fun ⦃j⦄ _ => (close q).zeros j)

theorem uniform (V : List Kind) (P : ∀ ⦃k⦄, KVar V k → Nat → Prop)
    (h : ∀ ⦃k⦄ (x : KVar V k), ∃ d, ∀ i ≥ d, P x i) :
    ∃ N, ∀ ⦃k⦄ (x : KVar V k), P x N := by
  suffices ∃ N, ∀ i ≥ N, ∀ ⦃k⦄ (x : KVar V k), P x i by
    obtain ⟨N,g⟩ := this
    exact ⟨N,g N (Nat.le_refl _)⟩
  induction V with
  | nil => exact ⟨0,fun _ _ ⦃_⦄ x => nomatch x⟩
  | cons k V ih =>
    obtain ⟨m,e⟩ := h .top
    obtain ⟨n,f⟩ := ih (fun ⦃_⦄ x => P (.old x)) (fun ⦃_⦄ x => h (.old x))
    refine ⟨m+n,fun i a ⦃_⦄ x => ?_⟩
    cases x with
    | top => exact e i (by omega)
    | old y => exact f i (by omega) y

theorem increment (k : Bounded 1 K) (s : KSub K K) :
    ∃ i d : Nat, ∀ A : Ty K, value (iterate s (i+1) A) ≤ value (iterate s i A) + d := by
  obtain ⟨i,e⟩ := uniform K (fun ⦃_⦄ x => Ready s x)
    (fun ⦃_⦄ x => later s x (LiftSite.bound k x))
  obtain ⟨d,g⟩ := uniform K (fun ⦃j⦄ x q =>
    (close q).lift j (env s (i+1) x) (env s i x) (env s i x)) e
  refine ⟨i,d,fun A => ?_⟩
  unfold value
  rw [observe,observe]
  exact (close d).eval A g

theorem bound (k : Bounded 1 K) (s : KSub K K) (A : Ty K) :
    ∃ i a b : Nat, ∀ n, value (iterate s (i+n) A) ≤ a+b*n := by
  obtain ⟨i,d,g⟩ := increment k s
  refine ⟨i,value (iterate s i A),d,fun n => ?_⟩
  induction n with
  | zero => simp
  | succ n ih =>
    have t := g (iterate s n A)
    rw [iterate_add,iterate_add,Nat.succ_add] at t
    rw [Nat.mul_succ,← Nat.add_assoc _ (d*n)]
    exact Nat.le_trans t (Nat.add_le_add_right ih _)

end Response
variable {D : Nat → Nat}

theorem one_iff : (graph D).Solution 1 ↔ Growth D 0 := by
  refine ⟨?_,fun h => (zero_iff.mpr h).raise (by decide)⟩
  intro h
  obtain ⟨K,A,s,t,k,_,_,_,c,e⟩ := graph_iff.mp h
  obtain ⟨i,a,b,p⟩ := Response.bound k s (A 0)
  exact ⟨a,b,fun n => Nat.le_trans (total_mono (Nat.le_add_left n i))
    (Nat.le_trans (total_le_value c e (i+n)) (p n))⟩

theorem least_two : Judgements (level 0) 2 ∧ ¬ Judgements (level 0) 1 := by
  refine ⟨(gap 0).1,fun h => floor 0 (zero_iff.mpr ?_)⟩
  exact one_iff.mp (graph_iff.mpr (judgement.mp h))

end TLCA12.Offset.Pattern.WalkRay
