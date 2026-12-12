import FrontierResearch.Lowering.SelfSteps

/-! A complete non-erasing round. A forbidden contraction stays visible.
The maximum refers to redexes already present, never a new boundary. -/
namespace FrontierResearch.Lowering.Sweep
open Problem5 Subject SingleRedex FixedOperator NormalHead

def step : Term → Term
  | .var i => .var i
  | .lam b => .lam (step b)
  | .app (.lam b) a =>
    if 0 < occurrences 0 (step b) then inst (step b) (step a)
    else .app (.lam (step b)) (step a)
  | .app f a => .app (step f) (step a)

theorem develops (m : Term) : Develop m (step m) := by
  fun_induction step m
  · exact .var _
  · exact .lam (by assumption)
  · exact .beta (by assumption) (by assumption) (by assumption)
  · exact .app (.lam (by assumption)) (by assumption)
  · exact .app (by assumption) (by assumption)

private theorem grows (e : Develop m n) (i : Nat) : occurrences i m ≤ occurrences i n := by
  induction e generalizing i with
  | var => exact Nat.le_refl _
  | lam _ ih => exact ih (i+1)
  | app _ _ ih jh => exact Nat.add_le_add (ih i) (jh i)
  | beta _ _ keep ih jh =>
    rw [RelevantSupport.occurrences_inst]
    exact Nat.add_le_add (ih (i+1))
      (Nat.le_trans (jh i) (Nat.le_mul_of_pos_right _ keep))

/-- All choices reach one common successor in one more parallel step. -/
theorem triangle (d : Develop m n) : Develop n (step m) := by
  induction d with
  | var => exact .var _
  | lam _ ih => exact .lam ih
  | @app f F a A df _ l r =>
    cases f with
    | var | app => rw [step]; exact .app l r; simp
    | lam b =>
      rw [step] at l
      rw [step]
      cases df
      cases l with
      | lam body =>
        split
        · exact .beta body r (by assumption)
        · exact .app (.lam body) r
  | beta _ _ keep l r =>
    rw [step, if_pos (Nat.lt_of_lt_of_le keep (grows l 0))]
    exact SelfSteps.plug l r

def run : Nat → Term → Term
  | 0, m => m
  | k+1, m => run k (step m)

/-- Exactly k steps, including idle steps. -/
def Path : Nat → Term → Term → Prop
  | 0, m, w => m = w
  | k+1, m, w => ∃ n, Develop m n ∧ Path k n w

theorem trace (k : Nat) (m : Term) : Path k m (run k m) := by
  induction k generalizing m with
  | zero => rfl
  | succ k ih => exact ⟨_,develops m,ih (step m)⟩

/-- Moving forward cannot increase the number of rounds needed. -/
theorem strip (path : Path k m w) (nf : redexes w = 0) (d : Develop m n) :
    Path k n w := by
  induction k generalizing m n with
  | zero =>
    change m = w at path
    subst m
    exact NestDepth.still nf d
  | succ k ih =>
    obtain ⟨u,first,rest⟩ := path
    exact ⟨_,triangle d,ih rest (triangle first)⟩

theorem optimal (path : Path k m w) (nf : redexes w = 0) : run k m = w := by
  induction k generalizing m with
  | zero => exact path
  | succ k ih =>
    obtain ⟨u,first,rest⟩ := path
    exact ih (strip rest nf (triangle first))

theorem normal_iff : redexes (run k m) = 0 ↔ ∃ w, Path k m w ∧ redexes w = 0 := by
  refine ⟨fun nf => ⟨_,trace k m,nf⟩,?_⟩
  rintro ⟨w,path,nf⟩
  rwa [optimal path nf]

theorem two_iff : redexes (run 2 m) = 0 ↔ SelfSteps.Two m := by
  rw [normal_iff]
  constructor
  · rintro ⟨w,⟨a,h,⟨b,i,rfl⟩⟩,nf⟩
    exact ⟨a,b,h,i,nf⟩
  · rintro ⟨a,b,h,i,nf⟩
    exact ⟨b,⟨a,h,b,i,rfl⟩,nf⟩

theorem three_iff : redexes (run 3 m) = 0 ↔ SelfSteps.Three m := by
  rw [normal_iff]
  constructor
  · rintro ⟨w,⟨a,h,⟨b,i,⟨c,j,rfl⟩⟩⟩,nf⟩
    exact ⟨a,b,c,h,i,j,nf⟩
  · rintro ⟨a,b,c,h,i,j,nf⟩
    exact ⟨c,⟨a,h,b,i,c,j,rfl⟩,nf⟩

end FrontierResearch.Lowering.Sweep
