import FrontierResearch.Lowering.SelfClient

/-! Reading back an arbitrary schedule. Parallel development respects
substitution. A term one round from a normal result still reaches that
same result in one round after any parallel development. -/
namespace FrontierResearch.Lowering.SelfSteps
open Problem5 Subject SingleRedex FixedOperator NormalHead
open FreeHeadLowering (bottom)
open RoundPairSupport (good_beta)
open NestDepth (Neutral app_nf still)
open NestPath (expand Ends)
open NestSpec (chain)

private theorem composition (b u : Term) (s : Nat → Term) :
    subst s (inst b u) = inst (subst (lift s) b) (subst s u) := by
  simp only [inst,TermCandidates.subst_subst]
  congr 1
  funext i
  cases i with
  | zero => rfl
  | succ i =>
    simp only [one,subst,lift,TermCandidates.subst_rename]
    exact ((VariableSpine.subst_vars (s i) id).trans (rename_id _)).symm

private theorem under (maps : ∀ i, Develop (s i) (t i)) :
    ∀ i, Develop (lift s i) (lift t i) := by
  rintro (_|i)
  · exact .var _
  · exact RoundPairTyping.dev_rename (maps i) _

theorem simultaneous (step : Develop m n) (maps : ∀ i, Develop (s i) (t i)) :
    Develop (subst s m) (subst t n) := by
  induction step generalizing s t with
  | var i => exact maps i
  | lam _ ih => exact .lam (ih (under maps))
  | app _ _ l r => exact .app (l maps) (r maps)
  | beta _ _ pos l r =>
    rw [composition]
    exact .beta (l (under maps)) (r maps) (by rwa [RelevantSupport.occurrences_lift])

theorem plug (fn : Develop b B) (arg : Develop u U) : Develop (inst b u) (inst B U) := by
  apply simultaneous fn (s := one u) (t := one U)
  rintro (_|i)
  · exact arg
  · exact .var _

theorem finish (last : Develop m w) (nf : redexes w = 0) (step : Develop m c) :
    Develop c w := by
  induction last generalizing c with
  | var i => cases step; exact .var _
  | lam _ ih =>
    cases step with
    | lam d => exact .lam (ih nf d)
  | @app f F a A df da l r =>
    obtain ⟨ne,nl,nr⟩ := app_nf nf
    cases step with
    | app f a => exact .app (l nl f) (r nr a)
    | beta => cases df; exact (ne _ rfl).elim
  | beta _ _ used l r =>
    obtain ⟨op,arg,_⟩ := good_beta (e := fun _ => bottom) ⟨nf,by simp⟩ used
    cases step with
    | app fn u =>
      cases fn with
      | lam b => exact .beta (l op.1 b) (r arg.1 u) used
    | beta b u _ => exact plug (l op.1 b) (r arg.1 u)

def Two (m : Term) := ∃ a w, Develop m a ∧ Develop a w ∧ redexes w = 0
def Three (m : Term) := ∃ a c w, Develop m a ∧ Develop a c ∧ Develop c w ∧ redexes w = 0

/-- Any delayed outer contraction can be moved into round one.
The body and argument still get to take their original first step. -/
theorem expose (path : Three (.app (.lam p) v)) :
    ∃ P V, Develop p P ∧ Develop v V ∧ Two (inst P V) := by
  obtain ⟨a,c,w,first,second,last,nf⟩ := path
  cases first with
  | beta body arg _ => exact ⟨_,_,body,arg,c,w,second,last,nf⟩
  | app fn arg =>
    cases fn with
    | lam body =>
      refine ⟨_,_,body,arg,?_⟩
      cases second with
      | beta x y _ => exact ⟨_,_,plug x y,last,nf⟩
      | app l y =>
        cases l with
        | lam x =>
          cases last with
          | app fn _ => cases fn; exact ((app_nf nf).1 _ rfl).elim
          | beta b a _ => exact ⟨_,_,plug x y,plug b a,nf⟩

theorem split (ne : Neutral f) (path : Two (.app f a)) : Two f ∧ Two a := by
  obtain ⟨c,w,d,l,nf⟩ := path
  cases d with
  | beta => exact (ne _ rfl).elim
  | app left right =>
    cases l with
    | app x y => exact ⟨⟨_,_,left,x,(app_nf nf).2.1⟩,⟨_,_,right,y,(app_nf nf).2.2⟩⟩
    | beta x y used =>
      obtain ⟨op,arg,_⟩ := good_beta (e := fun _ => bottom) ⟨nf,by simp⟩ used
      exact ⟨⟨_,_,left,.lam x,op.1⟩,⟨_,_,right,y,arg.1⟩⟩

private theorem catch_up (nf : redexes b = 0) (used : 0 < occurrences 0 b)
    (h : Develop (chain (.lam b) k m) c) :
    ∃ v, Develop m v ∧ Develop c (expand b k v) := by
  induction k generalizing c with
  | zero => exact ⟨c,h,.refl _⟩
  | succ k ih =>
    rw [chain] at h
    cases h with
    | app fn arg =>
      obtain ⟨v,d,j⟩ := ih arg
      rw [still (t := .lam b) nf fn]
      exact ⟨v,d,.beta (.refl _) j used⟩
    | beta body arg _ =>
      obtain ⟨v,d,j⟩ := ih arg
      rw [still nf body]
      exact ⟨v,d,plug (.refl _) j⟩

theorem read (nf : redexes b = 0) (used : 0 < occurrences 0 b)
    (path : Two (chain (.lam b) k m)) : Ends b k m := by
  obtain ⟨c,w,d,l,nw⟩ := path
  obtain ⟨v,prep,join⟩ := catch_up nf used d
  exact ⟨v,w,prep,finish l nw join,nw⟩

end FrontierResearch.Lowering.SelfSteps
