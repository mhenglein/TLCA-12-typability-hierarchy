import TLCA12.PatternCriterion
import TLCA12.PatternCollect

/-! A countable sequence of comparisons. One context, one filling and
one pair of substitutions are shared across all the indices. -/
namespace TLCA12.Offset.Pattern.WalkRay
open FomegaCollapse Scheme SpanTest
variable {K : List Kind} {D : Nat → Nat} {r : Nat}

def pile (k : Nat) (A : Ty K) : Ty K :=
  Nat.rec A (fun _ B => .arr B B) k

theorem pile_add (i j : Nat) (A : Ty K) :
    pile (i+j) A = pile i (pile j A) := by
  induction i with
  | zero => rw [Nat.zero_add]; rfl
  | succ i ih =>
    rw [Nat.succ_add]
    exact congrArg (fun B => Con.arr B B) ih

theorem pile_fits {A : Ty K} (h : A.Fits r) (k : Nat) : (pile k A).Fits r := by
  induction k with
  | zero => exact h
  | succ _ ih => exact ⟨ih,ih⟩

theorem pile_sub (u : KSub K K) (k : Nat) (A : Ty K) :
    (pile k A).sub u = pile k (A.sub u) := by
  induction k with
  | zero => rfl
  | succ _ ih => exact congrArg (fun B => Con.arr B B) ih

theorem pile_conv {A B : Ty K} (h : A.Conv B) (k : Nat) :
    (pile k A).Conv (pile k B) := by
  induction k with
  | zero => exact h
  | succ _ ih => exact .arr ih ih

def Realizes (D : Nat → Nat) (r : Nat) :=
  ∃ (K : List Kind) (A : Nat → Ty K) (s t : KSub K K),
    Bounded r K ∧ (∀ n, (A n).Fits r) ∧ KSub.Fits r s ∧ KSub.Fits r t ∧
    Commute s t ∧ ∀ n, ((A n).sub s).Conv (pile (D n) ((A (n+1)).sub t))

def pattern (n k : Nat) : Form Nat :=
  Nat.rec (.hole n) (fun _ B => .arr B B) k

theorem read_pattern (A : Nat → Ty K) (n k : Nat) :
    (pattern n k).read A = pile k (A n) := by
  induction k with
  | zero => rfl
  | succ _ ih => exact congrArg (fun B => Con.arr B B) ih

/-- Wrapping both patterns by one additional arrow makes the variable
test rigid for the very same witnesses, including zero-length blocks. -/
def Judgements (D : Nat → Nat) (r : Nat) :=
  ∃ (K : List Kind) (A : Nat → Ty K) (s t : KSub K K),
    Bounded r K ∧ (∀ n, (A n).Fits r) ∧ KSub.Fits r s ∧ KSub.Fits r t ∧
    Commute s t ∧ ∀ n, Ranked r [((pattern n 1).read A).sub s] (.var 0)
      (((pattern (n+1) (D n + 1)).read A).sub t)

theorem judgement : Judgements D r ↔ Realizes D r := by
  constructor
  · rintro ⟨K,A,s,t,k,f,u,v,c,g⟩
    refine ⟨K,A,s,t,k,f,u,v,c,fun n => ?_⟩
    have e := g n
    rw [read_pattern,read_pattern,pile_sub,pile_sub] at e
    exact (SpanTest.arrows e).1
  · rintro ⟨K,A,s,t,k,f,u,v,c,g⟩
    refine ⟨K,A,s,t,k,f,u,v,c,fun n => ?_⟩
    rw [read_pattern,read_pattern,pile_sub,pile_sub]
    exact (Ranked.var rfl (pile_fits ((f n).sub u) 1)).conv
      (.arr (g n) (g n)) (pile_fits ((f (n+1)).sub v) _)

/-- At (n,k), the intended type is the kth iterate of duplication at n.
Keeping all unused subtrees is harmless. -/
def graph (D : Nat → Nat) : Graph (Nat × Nat) where
  fork x a b := ∃ n k, x = (n,k+1) ∧ a = (n,k) ∧ b = (n,k)
  ask x y := ∃ n, x = (n,0) ∧ y = (n+1,D n)

theorem graph_iff : (graph D).Solution r ↔ Realizes D r := by
  constructor
  · rintro ⟨K,A,s,t,k,f,u,v,c,h,g⟩
    refine ⟨K,fun n => A (n,0),s,t,k,fun n => f _,u,v,c,fun n => ?_⟩
    have expand (i j : Nat) : (A (i,j)).Conv (pile j (A (i,0))) := by
      induction j with
      | zero => exact .refl _
      | succ j ih =>
        exact (h (a := (i,j)) (b := (i,j)) ⟨i,j,rfl,rfl,rfl⟩).trans (.arr ih ih)
    have a := (expand (n+1) (D n)).sub t
    rw [pile_sub] at a
    exact (g (y := (n+1,D n)) ⟨n,rfl,rfl⟩).trans a
  · rintro ⟨K,A,s,t,k,f,u,v,c,g⟩
    refine ⟨K,fun x => pile x.2 (A x.1),s,t,k,fun x => pile_fits (f _) _,u,v,c,?_,?_⟩
    · rintro _ _ _ ⟨i,j,rfl,rfl,rfl⟩
      exact .refl _
    · rintro _ _ ⟨n,rfl,rfl⟩
      dsimp only
      rw [pile_sub t]
      exact g n

def total (D : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => total D n + D n

def position (D : Nat → Nat) (x : Nat × Nat) : Int := total D x.1 - (x.2 : Int)

private theorem fork {x a b} (h : (graph D).fork x a b) :
    position D a = position D x + 1 ∧ position D b = position D x + 1 := by
  obtain ⟨n,k,rfl,rfl,rfl⟩ := h
  simp only [position]
  omega

private theorem link {x y k} (h : (graph D).Link x k y) :
    position D x = position D y := by
  induction h with
  | same => rfl
  | edge e =>
    obtain ⟨n,rfl,rfl⟩ := e
    simp [position,total]
  | rev _ ih => exact ih.symm
  | add _ _ ih jh => exact ih.trans jh
  | left _ f g ih | right _ f g ih =>
    have := fork f
    have := fork g
    omega

theorem advances {x y k} (h : (graph D).Down x k y) :
    position D x < position D y := by
  induction h with
  | left f | right f => have := fork f; omega
  | pre l _ h | post _ l h => have := link l; omega
  | add _ _ h g => omega

theorem passes (D : Nat → Nat) : (graph D).Safe ∧ (graph D).Aligned :=
  ⟨fun _ h => Int.lt_irrefl _ (advances h),
    fun ⦃_ _ _ _ _⦄ h => (Int.lt_irrefl _ (advances h)).elim⟩

end TLCA12.Offset.Pattern.WalkRay
