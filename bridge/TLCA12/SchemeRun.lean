import TLCA12.Scheme
import TLCA12.CostGap

/-!
One instance constraint permits arbitrarily many uses of the same
program. Neither orientation requires a fixed point of the substitution.
-/
namespace TLCA12.Scheme
open FomegaCollapse Spine Tm Cost

variable {r H q d n : Nat} {V : List Kind} {s : KSub V V}
  {P A B : Con V .star} {t : Tm}

/-- Allow different inputs, tables of declarations and results at each length.
Only the slope, intercept and quantifier-path budget must be uniform. -/
def Runs (r : Nat) (t : Tm) :=
  ∃ a b q : Nat, ∀ n : Nat, ∃ (W : List Kind) (Γ : OCtx W) (x : Tm) (C : Con W .star),
    Proof r (a+b*n) q Γ (rep t x n) C

def Out (r : Nat) (t : Tm) :=
  ∃ (V : List Kind) (P : Con V .star) (s : KSub V V),
    KSub.Fits r s ∧ Ranked r [] t (.arr P (P.sub s))

def In (r : Nat) (t : Tm) :=
  ∃ (V : List Kind) (P : Con V .star) (s : KSub V V),
    KSub.Fits r s ∧ Ranked r [] t (.arr (P.sub s) P)

theorem refl (h : EndAt r t) : Out r t ∧ In r t := by
  obtain ⟨V,P,ht⟩ := h
  have fit : KSub.Fits r (@KSub.identity V) := fun ⦃_⦄ _ h => h
  exact ⟨⟨V,P,_,fit,by rwa [Con.sub_id]⟩,⟨V,P,_,fit,by rwa [Con.sub_id]⟩⟩

private theorem ren_id (m : Tm) : m.ren id = m := by
  have e : Tm.up id = id := by funext i; cases i <;> rfl
  induction m <;> simp_all only [Tm.ren,id_eq]

private theorem under (h : Proof r H q [] t A) (B : Con V .star) :
    Proof r H q [B] t A := by
  have f := h.shift (Δ := [B]) id (by simp)
  rwa [ren_id] at f

private theorem powers (h : Proof r H q [] t (.arr A B)) (hs : KSub.Fits r s)
    (d0 : Shallow d s) (n : Nat) :
    Proof r (H+d*n) q [] t (.arr (iterate s n A) (iterate s n B)) := by
  induction n with
  | zero => simpa
  | succ n ih =>
    rw [Nat.mul_succ,← Nat.add_assoc]
    exact ih.sub hs d0

/-- The square may commute only up to constructor conversion. -/
def Commute (s u : KSub V V) :=
  ∀ A : Con V .star, ((A.sub s).sub u).Conv ((A.sub u).sub s)

theorem commutingRuns {u : KSub V V} (p : P.Fits r)
    (hs : KSub.Fits r s) (hu : KSub.Fits r u) (eq : Commute s u)
    (f : Ranked r [] t (.arr (P.sub s) (P.sub u))) : Runs r t := by
  obtain ⟨H,q,step⟩ := adequate.mp f
  obtain ⟨i,si⟩ := sub_bound s
  obtain ⟨j,uj⟩ := sub_bound u
  let d := max i j
  let a := max H (height (P.sub s))
  have ds : Shallow d s := fun ⦃_⦄ x => Nat.le_trans (si x) (Nat.le_max_left ..)
  have du : Shallow d u := fun ⦃_⦄ x => Nat.le_trans (uj x) (Nat.le_max_right ..)
  have swap (n : Nat) : (iterate u n (P.sub s)).Conv ((iterate u n P).sub s) := by
    induction n with
    | zero => exact .refl _
    | succ n ih => exact .trans (ih.sub u) (eq _)
  have go (n : Nat) :
      Proof r (a+d*n) q [iterate s n P] (rep t (.var 0) n) (iterate u n P) := by
    induction n with
    | zero => exact .var rfl p
    | succ n ih =>
      have w := powers step hu du n
      rw [iterate_sub] at w
      have h := iterate_height (P.sub s) du n
      rw [Nat.mul_succ,← Nat.add_assoc]
      exact .ap ((under w _).weaken (by unfold a; omega) (Nat.le_refl _))
        (.conv (ih.sub hs ds) (swap n).symm (iterate_fits f.fits.1 hu n)) (by unfold a; omega)
  exact ⟨a,d,q,fun n => ⟨V,_,_,_,go n⟩⟩

theorem outRuns (h : Out r t) : Runs r t := by
  obtain ⟨V,P,s,hs,f⟩ := h
  exact commutingRuns (s := KSub.identity) (P := P) f.fits.1
    (fun ⦃_⦄ _ h => h) hs (by intro A; simp only [Con.sub_id]; exact .refl _) (by rwa [Con.sub_id])

theorem inRuns (h : In r t) : Runs r t := by
  obtain ⟨V,P,s,hs,f⟩ := h
  exact commutingRuns (u := KSub.identity) (P := P) f.fits.2
    hs (fun ⦃_⦄ _ h => h) (by intro A; simp only [Con.sub_id]; exact .refl _) (by rwa [Con.sub_id])

private theorem scalePayload (q H : Nat) :
    payload q H = payload q 1 * H := by
  have step (k : Nat) :
      Nat.repeat (grow q) k H = Nat.repeat (grow q) k 1 * H := by
    induction k with
    | zero => exact (Nat.one_mul _).symm
    | succ k ih =>
      change grow q _ = grow q _ * H
      rw [ih,grow,grow,Nat.add_mul,Nat.mul_assoc]
  exact step 7

private theorem scaleStep (q H : Nat) :
    stepCost q H = stepCost q 1 * H := by
  unfold stepCost originCost grow
  rw [scalePayload q H,Nat.add_mul,Nat.mul_assoc,Nat.mul_assoc,Nat.one_mul,Nat.add_mul,
    Nat.mul_assoc]

private theorem moreLevels {i j : Nat} (e : i ≤ j) (x : Nat) :
    tower i x ≤ tower j x := by
  induction e with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (Nat.le_of_lt Nat.lt_two_pow_self)

/-- No affine depth bound works at a smaller order, even when each
unrolling is allowed a separately chosen input and result. -/
theorem noRuns {j : Nat} (e : r ≤ j) : ¬ Runs r (witness j) := by
  rintro ⟨a,b,q,h⟩
  let c := payload q 1
  let d := stepCost q 1
  obtain ⟨m,big⟩ := exceed 0 (max (c+d) (a+b*2)) (max (d+d) (b+b))
  rw [tower_zero,tower_succ,tower_zero] at big
  have lt (u v : Nat) (x : u ≤ max (c+d) (a+b*2)) (y : v ≤ max (d+d) (b+b)) :
      u + v*m < 2^m :=
    Nat.lt_of_le_of_lt (Nat.add_le_add x (Nat.mul_le_mul_right _ y)) big
  have left : c + (m+m+1)*d < 2^m := by
    have small := lt (c+d) (d+d) (Nat.le_max_left ..) (Nat.le_max_left ..)
    rw [Nat.mul_comm _ d,Nat.mul_add,Nat.mul_one,Nat.mul_add]
    rw [Nat.add_mul] at small
    omega
  have right : a+b*(m+m+2) < 2^m := by
    have small := lt (a+b*2) (b+b) (Nat.le_max_right ..) (Nat.le_max_right ..)
    rw [Nat.mul_add,Nat.mul_add]
    rw [Nat.add_mul] at small
    omega
  obtain ⟨W,Γ,x,C,p⟩ := h (m+m+2)
  have low := unrolled p
  rw [scalePayload,scaleStep,← Nat.mul_assoc,← Nat.add_mul] at low
  have strict : (c+(m+m+1)*d)*(a+b*(m+m+2)) < 2^(m+m) := by
    rw [Nat.pow_add]
    exact Nat.mul_lt_mul_of_lt_of_lt left right
  have high := Nat.le_trans (tower_mono r (Nat.le_of_lt strict)) (moreLevels e _)
  rw [tower_push] at high
  exact Nat.not_succ_le_self _ (Nat.le_trans low high)

theorem hierarchy (r j : Nat) :
    (Out r (witness j) ↔ j < r) ∧ (In r (witness j) ↔ j < r) ∧
    (Runs r (witness j) ↔ j < r) := by
  have pos (h : j < r) := refl ((show EndAt (j+1) (witness j) from
    ⟨[],_,Positive.witness j⟩).mono h)
  have neg (h : Runs r (witness j)) : j < r := Nat.lt_of_not_ge (fun e => noRuns e h)
  exact ⟨⟨fun h => neg (outRuns h),fun e => (pos e).1⟩,
    ⟨fun h => neg (inRuns h),fun e => (pos e).2⟩,⟨neg,fun e => outRuns (pos e).1⟩⟩

end TLCA12.Scheme
