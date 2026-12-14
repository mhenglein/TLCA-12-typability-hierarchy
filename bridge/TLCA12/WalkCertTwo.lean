import TLCA12.WalkCertCost

/-! A common start time and multiplier for every successive pair
of environments. The bound applies to every proper test, provided
there is no final substitution. -/
namespace TLCA12.Offset.Pattern.WalkRay.Response.Scale
open FomegaCollapse Spine
variable {K : List Kind} {i j k : Kind} {I : Type}

theorem together {X : Type} (xs : List X) (P : X → Nat → Prop)
    (h : ∀ x ∈ xs, ∃ n, ∀ m ≥ n, P x m) :
    ∃ n, ∀ m ≥ n, ∀ x ∈ xs, P x m := by
  induction xs with
  | nil => exact ⟨0,by simp⟩
  | cons a xs ih =>
    obtain ⟨n,f⟩ := h a List.mem_cons_self
    obtain ⟨l,g⟩ := ih (fun x u => h x (List.mem_cons_of_mem _ u))
    refine ⟨n+l,fun m e x u => ?_⟩
    rcases List.mem_cons.mp u with rfl|u
    · exact f m (by omega)
    · exact g m (by omega) x u

theorem weaken {C D a b} (e : C ≤ D) (h : Le C a b) : Le D a b :=
  Nat.le_trans h (Nat.mul_le_mul_right _ (Nat.succ_le_succ e))

variable (s : KSub K K) (v : KVar K k) {h : Plan k}

theorem eventual (e : k.order ≤ 2) (l : h ∈ plans k 0) :
    ∃ n, ∀ i ≥ n, ∀ j < 0 + arity k,
      Uses (valueAt s v h (i+1)) j → Uses (valueAt s v h i) j := by
  let P := fun j i => Uses (valueAt s v h (i+1)) j → Uses (valueAt s v h i) j
  suffices ∃ n, ∀ i ≥ n, ∀ j ∈ List.range (0 + arity k), P j i by
    simpa only [List.mem_range] using this
  apply together
  intro j _
  by_cases hit : ∃ t, Uses (valueAt s v h t) j
  · obtain ⟨t,p⟩ := hit
    exact ⟨t,fun _ b _ x => Nat.le_trans (p x) (grows s v e l b x)⟩
  · exact ⟨0,fun i _ p => (hit ⟨i+1,p⟩).elim⟩

def Works (s : KSub K K) (v : KVar K k) (h : Plan k) (i C : Nat) :=
  ∀ p y z r t, Inputs C k (h (p,y)) (h (p,z)) (h (p,r)) (h (p,t)) →
    Four C (valueAt s v h (i+1) (p,y)) (valueAt s v h (i+1) (p,z))
      (valueAt s v h i (p,r)) (valueAt s v h i (p,t))

theorem self (C n : Nat) : Quad C k (env s n v) (env s n v) (env s n v) (env s n v) :=
  (fundamental (iterate s n (.var v)) (C := C) (a := zeros K)
    (b := zeros K) (c := zeros K) (d := zeros K) (fun ⦃_⦄ _ => q_zero ..)).2.2.2.2

theorem ready (e : k.order ≤ 2) (l : h ∈ plans k 0) :
    ∃ n, ∀ i ≥ n, ∃ B, ∀ C ≥ B, Works s v h i C := by
  by_cases stop : ∃ n, Varies (valueAt s v h n)
  · obtain ⟨n,u⟩ := stop
    refine ⟨n,fun i f => ⟨0,fun C _ p y z r t b => ?_⟩⟩
    rw [frozen s v e l (show n ≤ i+1 by omega) u,
        frozen s v e l (show n ≤ i+1 by omega) u,
        frozen s v e l f u,frozen s v e l f u]
    exact test (self s v C n) b
  obtain ⟨n,u⟩ := eventual s v e l
  have cc (m) := (cost e (good_env s m v) l).resolve_left (fun p => stop ⟨m,p⟩)
  refine ⟨n,fun i f => ?_⟩
  obtain ⟨B,g⟩ := (cc (i+1)).2 (valueAt s v h i) (u i f)
  refine ⟨B,fun C le p y z r t _ => ?_⟩
  have same (m) : Same (valueAt s v h m) := (cc m).1
  rw [same (i+1) (p,z) (p,y) rfl,same i (p,r) (p,y) rfl,same i (p,t) (p,y) rfl]
  exact ⟨weaken le (g (p,y)),weaken le (g (p,y)),.inl ⟨rfl,rfl⟩⟩

theorem combine (e : k.order ≤ 2) :
    ∃ n, ∀ i ≥ n, ∃ B, ∀ C ≥ B,
      Q C k (env s (i+1) v) (env s (i+1) v) (env s i v) (env s i v) := by
  obtain ⟨n,g⟩ := together (plans k 0)
    (fun h i => ∃ B, ∀ C ≥ B, Works s v h i C) (fun _ l => ready s v e l)
  refine ⟨n,fun i f => ?_⟩
  obtain ⟨B,u⟩ := together (plans k 0) (fun h C => Works s v h i C) (g i f)
  refine ⟨B,fun C m => ⟨good_env s _ v,good_env s _ v,good_env s _ v,good_env s _ v,introQuad ?_⟩⟩
  intro a b c d p
  obtain ⟨h,l,x,y,z,r,t,rfl,rfl,rfl,rfl⟩ := cover e p 0
  exact u C m h l x y z r t p

open Scheme SpanTest

theorem jump (e : Bounded 2 K) :
    ∃ i C, ∀ A : Ty K, Le C (value (iterate s (i+1) A)) (value (iterate s i A)) := by
  let P := fun ⦃k⦄ (x : KVar K k) i C =>
    Q C k (env s (i+1) x) (env s (i+1) x) (env s i x) (env s i x)
  obtain ⟨i,h⟩ := uniform K (fun ⦃_⦄ x i => ∃ B, ∀ C ≥ B, P x i C)
    (fun ⦃_⦄ x => combine s x (LiftSite.bound e x))
  obtain ⟨C,g⟩ := uniform K (fun ⦃_⦄ x => P x i) h
  refine ⟨i,C,fun A => ?_⟩
  unfold value
  rw [observe,observe]
  exact (fundamental A (C := C) (a := env s (i+1)) (b := env s (i+1))
    (c := env s i) (d := env s i) g).2.2.2.2.1

theorem scale (e : Bounded 2 K) (A : Ty K) :
    ∃ i a b, ∀ n, value (iterate s (i+n) A) + 1 ≤ 2^(a+b*n) := by
  obtain ⟨i,C,u⟩ := jump s e
  refine ⟨i,value (iterate s i A),C,fun n => ?_⟩
  have eq (j n) : iterate s j (iterate s n A) = iterate s (n+j) A := by
    induction j with
    | zero => rfl
    | succ _ ih => exact congrArg (Con.sub s) ih
  induction n with
  | zero => rw [Nat.mul_zero,Nat.add_zero,Nat.add_zero]; exact Nat.lt_two_pow_self
  | succ n ih =>
    have t := u (iterate s n A)
    rw [eq,eq,show n+(i+1) = i+(n+1) by omega,Nat.add_comm n i] at t
    rw [Nat.mul_succ C n,← Nat.add_assoc (value (iterate s i A)) (C*n) C,Nat.pow_add,Nat.mul_comm]
    exact Nat.le_trans t (Nat.mul_le_mul (Nat.lt_two_pow_self (n := C)) ih)

theorem exponential (e : Bounded 2 K) (A : Ty K) :
    ∃ a b, ∀ n, value (iterate s n A) + 1 ≤ 2^(a+b*n) := by
  obtain ⟨i,a,b,h⟩ := scale s e A
  refine ⟨a,b,fun n => Nat.le_trans (Nat.succ_le_succ ?_) (h n)⟩
  let ρ : Bool → Assignment K := fun t => if t then env s i else zeros K
  have p := mono.eval (iterate s n A) (ρ := ρ) (fun ⦃_⦄ _ => mono_zero rfl)
  unfold value
  rw [Nat.add_comm i,compose]
  exact p

end TLCA12.Offset.Pattern.WalkRay.Response.Scale

namespace TLCA12.Offset.Pattern.WalkRay
open FomegaCollapse Spine
variable {D : Nat → Nat}

theorem two_iff : (graph D).Solution 2 ↔ Growth D 1 := by
  refine ⟨?_,fun h => graph_iff.mpr (nonlinear (r := 0) h)⟩
  intro h
  obtain ⟨K,A,s,t,k,_,_,_,c,e⟩ := graph_iff.mp h
  obtain ⟨a,b,p⟩ := Response.Scale.exponential s k (A 0)
  refine ⟨a,b,fun n => ?_⟩
  have u := count c e n 0
  rw [Nat.zero_add] at u
  have := p n
  rw [tower_succ,tower_zero]
  omega

theorem least_three : Judgements (level 1) 3 ∧ ¬ Judgements (level 1) 2 := by
  refine ⟨(gap 1).1,fun h => ?_⟩
  obtain ⟨a,b,p⟩ := two_iff.mp (graph_iff.mpr (judgement.mp h))
  obtain ⟨n,e⟩ := exceed 1 (a+b) b
  have u := p (n+1)
  rw [total,Nat.mul_succ,show a+(b*n+b) = a+b+b*n by omega] at u
  unfold level at u
  omega

end TLCA12.Offset.Pattern.WalkRay
