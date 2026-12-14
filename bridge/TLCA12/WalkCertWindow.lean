import TLCA12.WalkCertGrowth

/-! All finite prefixes have closed identity solutions. Even observations
at *all* pairs of powers can be filled when allowed to vary independently. -/
namespace TLCA12.Offset.Pattern.WalkRay
open FomegaCollapse Scheme SpanTest
variable {D : Nat → Nat}

def before (D : Nat → Nat) (N : Nat) : Graph (Nat × Nat) where
  fork := (graph D).fork
  ask x y := (graph D).ask x y ∧ x.1 < N

theorem finite_requests (D : Nat → Nat) (N : Nat) : (before D N).Solution 0 := by
  let b := fun n => total D N - total D n
  let A := fun x : Nat × Nat => pile x.2 (pile (b x.1) (defaultTy []))
  refine ⟨[],A,KSub.identity,KSub.identity,by simp [Bounded],
    fun _ => pile_fits (pile_fits (show (defaultTy []).Fits 0 from ⟨Nat.le_refl _,Nat.le_refl _⟩) _) _,
    fun ⦃_⦄ _ h => h,fun ⦃_⦄ _ h => h,fun _ => .refl _,?_,?_⟩
  · rintro _ _ _ ⟨n,k,rfl,rfl,rfl⟩
    exact .refl _
  · rintro _ _ ⟨⟨n,rfl,rfl⟩,lt⟩
    change n < N at lt
    have bound := total_mono (D := D) (show n+1 ≤ N from lt)
    have e : b n = D n + b (n+1) := by
      unfold b
      rw [total] at bound ⊢
      omega
    rw [Con.sub_id,Con.sub_id]
    change (pile (b n) _).Conv (pile (D n) (pile (b (n+1)) _))
    rw [e,pile_add]
    exact .refl _

def depth (D : Nat → Nat) (n i : Nat) := total D (n+i) - total D n

theorem depth_step (D : Nat → Nat) (n i : Nat) :
    depth D n (i+1) = D n + depth D (n+1) i := by
  have h := total_mono (D := D) (Nat.le_add_right (n+1) i)
  unfold depth
  rw [show n+(i+1) = n+1+i by omega]
  have g := show total D (n+1) = total D n + D n from rfl
  omega

/-- Weakening the demand that observations arise from two *fixed*
substitutions, keep all the fork and shifted request equations. -/
def Grid {V : Type} (G : Graph V) :=
  ∃ A : V → Nat → Nat → Ty [],
    (∀ x i j, (A x i j).Fits 0) ∧
    (∀ ⦃x a b⦄, G.fork x a b → ∀ i j, A x i j = .arr (A a i j) (A b i j)) ∧
    (∀ ⦃x y⦄, G.ask x y → ∀ i j, A x (i+1) j = A y i (j+1))

theorem grid (D : Nat → Nat) : Grid (graph D) := by
  refine ⟨fun x i _ => pile x.2 (pile (depth D x.1 i) (defaultTy [])),
    fun _ _ _ => pile_fits (pile_fits (show (defaultTy []).Fits 0 from ⟨Nat.le_refl _,Nat.le_refl _⟩) _) _,?_,?_⟩
  · rintro _ _ _ ⟨n,k,rfl,rfl,rfl⟩ i j
    rfl
  · rintro _ _ ⟨n,rfl,rfl⟩ i j
    dsimp only
    rw [depth_step,pile_add]
    rfl

theorem finite_judgements (D : Nat → Nat) (N : Nat) :
    ∃ A : Nat → Ty [], (∀ n, (A n).Fits 0) ∧
      ∀ n < N, Ranked 0 [(pattern n 1).read A] (.var 0)
        ((pattern (n+1) (D n + 1)).read A) := by
  let A := fun n => pile (total D N - total D n) (defaultTy [])
  have f (n) : (A n).Fits 0 := pile_fits (show (defaultTy []).Fits 0 from ⟨Nat.le_refl _,Nat.le_refl _⟩) _
  refine ⟨A,f,fun n lt => ?_⟩
  have bound := total_mono (D := D) (show n+1 ≤ N from lt)
  have eq : A n = pile (D n) (A (n+1)) := by
    unfold A
    rw [← pile_add]
    rw [total] at bound ⊢
    congr 1
    omega
  rw [read_pattern,read_pattern]
  exact (Ranked.var rfl (pile_fits (f n) 1)).conv
    (.arr (by rw [eq]; exact .refl _) (by rw [eq]; exact .refl _)) (pile_fits (f _) _)

end TLCA12.Offset.Pattern.WalkRay
