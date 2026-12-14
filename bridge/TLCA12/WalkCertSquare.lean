import TLCA12.WalkCertReserve

/-! Starting at duplication instead of an arrow with a fixed domain,
iterate Peng's square and apply the lower seeds. -/
namespace TLCA12.Offset.Pattern.WalkRay
open FomegaCollapse Scheme SpanTest Spine Positive
variable {K W : List Kind} {r l : Nat}

def seed : (r : Nat) → {K : List Kind} → Con K (κ (r+1))
  | 0,_ => .lam (.arr (.var .top) (.var .top))
  | r+1,K => initial (r+1) K

theorem seed_fits (h : r+1 ≤ l) : (seed r (K := K)).Fits l := by
  cases r with
  | zero => exact ⟨h,Nat.zero_le _,Nat.zero_le _⟩
  | succ => exact initial_fits h K

theorem seed_sub (s : KSub K W) (r : Nat) : (seed r).sub s = seed r := by
  cases r <;> rfl

def boost (r n : Nat) (f : Con K (κ (r+1))) : Con K (κ (r+1)) :=
  Nat.rec f (fun _ g => square r g) n

theorem boost_add (r m n : Nat) (f : Con K (κ (r+1))) :
    boost r (m+n) f = boost r n (boost r m f) := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (square r) ih

theorem boost_sub (s : KSub K W) (r n : Nat) (f : Con K (κ (r+1))) :
    (boost r n f).sub s = boost r n (f.sub s) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (square r (boost r n f)).sub s = _
    rw [square_sub,ih]
    rfl

theorem boost_fits (h : r+1 ≤ l) {f : Con K (κ (r+1))} (a : f.Fits l) (n : Nat) :
    (boost r n f).Fits l := by
  induction n with
  | zero => exact a
  | succ n ih => exact square_fits h ih

def feed : (r : Nat) → {K : List Kind} → Con K (κ (r+1)) → Ty K → Ty K
  | 0,_,f,A => .ap f A
  | r+1,_,f,A => feed r (.ap f (seed r)) A

theorem feed_fits (h : r+1 ≤ l) {f : Con K (κ (r+1))} {A : Ty K}
    (a : f.Fits l) (b : A.Fits l) : (feed r f A).Fits l := by
  induction r with
  | zero => exact ⟨a,b⟩
  | succ r ih => exact ih (by omega) ⟨a,seed_fits (by omega)⟩

theorem feed_sub (s : KSub K W) (r : Nat) (f : Con K (κ (r+1))) (A : Ty K) :
    (feed r f A).sub s = feed r (f.sub s) (A.sub s) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [feed,ih,feed]
    change feed r (.ap (f.sub s) ((seed r).sub s)) (A.sub s) = _
    rw [seed_sub]
    rfl

theorem feed_conv {f g : Con K (κ (r+1))} (h : f.Conv g) (A : Ty K) :
    (feed r f A).Conv (feed r g A) := by
  induction r with
  | zero => exact .ap h (.refl _)
  | succ r ih => exact ih (.ap h (.refl _))

/-- Abstract the action of the seed on its argument. After n squares
we can take 2^n steps of any witnessed action. -/
theorem steps (f : Con K (κ (r+1))) (A : Nat → Con K (κ r))
    (h : ∀ k, (Con.ap f (A k)).Conv (A (k+1))) (n k : Nat) :
    (Con.ap (boost r n f) (A k)).Conv (A (k+2^n)) := by
  induction n generalizing k with
  | zero => exact h k
  | succ n ih =>
    rw [Nat.pow_succ,Nat.mul_two,← Nat.add_assoc]
    exact (square_beta r (boost r n f) _).trans
      ((Con.Conv.ap (.refl _) (ih k)).trans (ih (k+2^n)))

theorem generates (r n : Nat) (A : Ty K) :
    (feed r (boost r n (seed r)) A).Conv (pile (tower (r+1) n) A) := by
  induction r generalizing n with
  | zero =>
    have h (k : Nat) : (Con.ap (seed 0) (pile k A)).Conv (pile (k+1) A) :=
      .beta _ _
    exact steps (r := 0) (seed 0) (fun k => pile k A) h n 0 |>.trans (by
      rw [Nat.zero_add]; exact .refl _)
  | succ r ih =>
    have h := steps (r := r+1) (seed (r+1))
      (fun k => boost r k (seed r (K := K)))
      (fun _ => initial_beta r _) n 0
    rw [Nat.zero_add] at h
    rw [feed,← tower_push]
    exact (feed_conv h A).trans (ih _)

end TLCA12.Offset.Pattern.WalkRay
