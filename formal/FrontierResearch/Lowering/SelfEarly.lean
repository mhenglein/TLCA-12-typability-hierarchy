import FrontierResearch.Lowering.SelfPath

/-! The exact difference between the schedule test and the original
typing test. The two paths for the same input need not agree. -/
namespace FrontierResearch.Lowering.SelfEarly
open Problem5 Subject SingleRedex FixedOperator NormalHead
open NestDepth (Neutral Finishes)
open NestPath (Ends expand)
open BatchSpec (Active)

private theorem grows (e : Develop m n) (i : Nat) : occurrences i m ≤ occurrences i n := by
  induction e generalizing i with
  | var => exact Nat.le_refl _
  | lam _ ih => exact ih (i+1)
  | app _ _ ih jh => exact Nat.add_le_add (ih i) (jh i)
  | beta _ _ keep ih jh =>
    rw [RelevantSupport.occurrences_inst]
    exact Nat.add_le_add (ih (i+1))
      (Nat.le_trans (jh i) (Nat.le_mul_of_pos_right _ keep))

/-- Simultaneously chosen contractions can be joined. A contracted
binder remains used below a further non-erasing development. -/
theorem diamond (left : Develop a b) (right : Develop a c) :
    ∃ d, Develop b d ∧ Develop c d := by
  induction left generalizing c with
  | var => cases right; exact ⟨_,.var _,.var _⟩
  | lam _ ih =>
    cases right with
    | lam h =>
      obtain ⟨_,l,r⟩ := ih h
      exact ⟨_,.lam l,.lam r⟩
  | app funstep _ f u =>
    cases right with
    | app fn arg =>
      obtain ⟨_,l,r⟩ := f fn
      obtain ⟨_,x,y⟩ := u arg
      exact ⟨_,.app l x,.app r y⟩
    | beta fn arg keep =>
      obtain ⟨_,l,r⟩ := f (.lam fn)
      obtain ⟨_,x,y⟩ := u arg
      cases r with
      | lam j =>
        have pos := Nat.lt_of_lt_of_le keep (grows j 0)
        -- A development of a lambda also starts here at a lambda.
        cases funstep
        cases l with
        | lam i => exact ⟨_,.beta i x pos,SelfSteps.plug j y⟩
  | beta _ _ keep f u =>
    cases right with
    | app fn arg =>
      cases fn with
      | lam body =>
        obtain ⟨_,l,r⟩ := f body
        obtain ⟨_,x,y⟩ := u arg
        exact ⟨_,SelfSteps.plug l x,.beta r y (Nat.lt_of_lt_of_le keep (grows l 0))⟩
    | beta fn arg _ =>
      obtain ⟨_,l,r⟩ := f fn
      obtain ⟨_,x,y⟩ := u arg
      exact ⟨_,SelfSteps.plug l x,SelfSteps.plug r y⟩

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
