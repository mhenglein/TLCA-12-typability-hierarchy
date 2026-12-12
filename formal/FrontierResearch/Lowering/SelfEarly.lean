import FrontierResearch.Lowering.Sweep
import FrontierResearch.Lowering.SelfPath

/-! The exact difference between the schedule test and the original
typing test. The two paths for the same input need not agree. -/
namespace FrontierResearch.Lowering.SelfEarly
open Problem5 Subject SingleRedex FixedOperator NormalHead
open NestDepth (Neutral Finishes)
open NestPath (Ends expand)
open BatchSpec (Active)

/-- Both choices reach the same complete development. -/
theorem diamond (left : Develop a b) (right : Develop a c) :
    ∃ d, Develop b d ∧ Develop c d :=
  ⟨_,Sweep.triangle left,Sweep.triangle right⟩

/-- Two rounds to a normal image. An operator that calls its argument
requires any final leading lambda to be visible after the first round. -/
def Early (b m : Term) :=
  ∃ t u, Develop m t ∧ Develop t u ∧ redexes u = 0 ∧
    (Active (.lam b) → Neutral t → Neutral u)

private theorem reveal (nf : redexes b = 0) (used : 0 < occurrences 0 b)
    (test : Ends b (k+1) m) : Early b m := by
  induction k with
  | succ k ih => exact ih (NestPath.shorter used test)
  | zero =>
    obtain ⟨t,w,d,last,nw⟩ := test
    obtain ⟨u,step,nu,_⟩ := BatchAdvance.recover (v := t) used last nw
    refine ⟨t,u,d,step,nu,?_⟩
    intro act ne c eq
    obtain ⟨z,e⟩ := BatchVisible.visible nf act step nu last nw ⟨c,eq⟩
    exact ne z e

private theorem advance (step : Develop t u) (k : Nat) :
    Develop (expand b k t) (expand b k u) := by
  induction k with
  | zero => exact step
  | succ k ih => exact SelfSteps.plug (.refl _) ih

/-- Write the entire expansion as one substitution for a fresh hole. -/
private theorem template (b : Term) (k : Nat) :
    ∃ c, ∀ v, inst c v = expand b k v := by
  induction k with
  | zero => exact ⟨.var 0, fun _ => rfl⟩
  | succ k ih =>
    obtain ⟨p,h⟩ := ih
    let s : Nat → Term := fun | 0 => p | i+1 => .var (i+1)
    refine ⟨subst s b,?_⟩
    intro v
    change subst (one v) (subst s b) = subst (one (expand b k v)) b
    rw [TermCandidates.subst_subst]
    congr 1
    funext i
    cases i with
    | zero => exact h v
    | succ => rfl

/-- The two-round path for the operand can differ from the path
under the binder. Its normal result always passes the final test. -/
theorem reconcile (first : Develop m t) (second : Develop t u) (nu : redexes u = 0)
    (prep : ∃ a, Develop m a ∧ Ends b k a) : Finishes b u k := by
  obtain ⟨a,one,V,w,two,last,nw⟩ := prep
  obtain ⟨p,ap,tp⟩ := diamond one first
  obtain ⟨q,vq,pq⟩ := diamond two ap
  have qu := SelfSteps.finish (SelfSteps.finish second nu tp) nu pq
  have next := SelfSteps.finish last nw (advance vq k)
  have final := SelfSteps.finish next nw (advance qu k)
  exact ⟨w,final,nw⟩

/-- The exact test under an arbitrary three-round path. -/
theorem iff_early (nf : redexes b = 0) (used : 0 < occurrences 0 b)
    (prep : ∃ a, Develop m a ∧ Ends b (k+1) a) :
    Ends b (k+1) m ↔ Early b m := by
  refine ⟨reveal nf used,?_⟩
  rintro ⟨t,u,first,second,nu,vis⟩
  by_cases act : Active (.lam b)
  case neg =>
    have safe : ∀ w, UniformArrowOperand.calls 0 b = true → Neutral w :=
      fun _ hit => (act ((BatchVisible.active_test nf).mpr hit)).elim
    have all : ∀ i, Finishes b t i := by
      intro i
      induction i with
      | zero => exact ⟨u,second,nu⟩
      | succ i ih =>
        obtain ⟨w,l,nw⟩ := ih
        exact ⟨_,NestDepth.extend nf l nw (safe w)⟩
    obtain ⟨w,d,nw⟩ := all (k+1)
    exact ⟨t,w,first,d,nw⟩
  obtain ⟨w,final,nw⟩ := reconcile first second nu prep
  obtain ⟨c,h⟩ := template b (k+1)
  rw [← h] at final
  exact ⟨t,w,first,by rw [← h]; exact NestDepth.replay_visible (vis act) second nu final,nw⟩

end FrontierResearch.Lowering.SelfEarly
