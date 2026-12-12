import FrontierResearch.Lowering.SelfSteps

/-! A three-round criterion with no choice of schedule in the premise.
External inputs may also develop under the outer binder in round one. -/
namespace FrontierResearch.Lowering.SelfPath
open Problem5 Subject SingleRedex FixedOperator NormalHead
open NestDepth (Neutral Finishes still)
open NestPath (Ends expand body)
open NestSpec (chain)
open SelfSteps (Two Three)

def Prepared (b : Term) (xs : List (Nat × Term)) :=
  ∀ a ∈ xs, ∃ v, Develop a.2 v ∧ Ends b a.1 v

private abbrev d := Term.var 0

private theorem spine (e : Develop (body xs) t) (u : Term) : Neutral (inst t u) := by
  induction xs generalizing t with
  | nil =>
    rw [body] at e
    cases e
    intro c h; contradiction
  | cons a xs ih =>
    obtain ⟨k,m⟩ := a
    rw [body] at e
    generalize eq : body xs = f at e
    cases e with
    | app => intro c h; contradiction
    | beta =>
      have ne := ih (by rw [eq]; exact .refl _)
      exact (ne _ rfl).elim

private theorem chain_read (h : Develop (chain d k m) z) (u : Term) :
    ∃ v, Develop (inst m u) v ∧ inst z u = chain u k v := by
  induction k generalizing z with
  | zero => exact ⟨_,SelfSteps.plug h (.refl u),rfl⟩
  | succ k ih =>
    rw [chain] at h
    cases h with
    | app left right =>
      cases left
      obtain ⟨v,prep,eq⟩ := ih right
      exact ⟨v,prep,congrArg (Term.app u) eq⟩

private theorem inputs (nf : redexes b = 0) (used : 0 < occurrences 0 b)
    (e : Develop (body xs) t) (path : Two (inst t (.lam b))) : Prepared b xs := by
  induction xs generalizing t with
  | nil => intro a h; contradiction
  | cons a xs ih =>
    obtain ⟨k,m⟩ := a
    rw [body] at e
    generalize eq : body xs = f at e
    cases e with
    | beta =>
      have ne := spine (xs := xs) (by rw [eq]; exact .refl _) (.lam b)
      exact (ne _ rfl).elim
    | app left right =>
      subst f
      obtain ⟨prev,call⟩ := SelfSteps.split (spine left (.lam b)) path
      obtain ⟨v,prep,eqv⟩ := chain_read right (.lam b)
      unfold inst at eqv
      rw [eqv] at call
      intro a ha
      rcases List.mem_cons.mp ha with rfl | tail
      · have cancel : inst (rename Nat.succ m) (.lam b) = m := by
          simp only [inst,TermCandidates.subst_rename]
          exact (VariableSpine.subst_vars m id).trans (rename_id _)
        rw [cancel] at prep
        exact ⟨v,prep,SelfSteps.read nf used call⟩
      · exact ih left prev a tail

private theorem step_chain (e : Develop m v) (k : Nat) :
    Develop (chain d k m) (chain d k v) := by
  induction k with
  | zero => exact e
  | succ _ ih => exact .app (.var _) ih

private theorem prepare (ok : Prepared b xs) :
    ∃ ys, Develop (body xs) (body ys) ∧ (∀ a ∈ ys, Ends b a.1 a.2) ∧
      ((∀ a ∈ xs, 0 < a.1) → xs ≠ [] → 0 < occurrences 0 (body ys)) := by
  induction xs with
  | nil => exact ⟨[],.var _,by simp,by simp⟩
  | cons a xs ih =>
    obtain ⟨k,m⟩ := a
    obtain ⟨v,prep,test⟩ := ok (k,m) (by simp)
    obtain ⟨ys,dev,tests,_⟩ := ih (fun a ha => ok a (by simp [ha]))
    refine ⟨(k,v)::ys,.app dev (step_chain (RoundPairTyping.dev_rename prep Nat.succ) k),?_,?_⟩
    · intro a ha
      rcases List.mem_cons.mp ha with rfl | tail
      · exact test
      · exact tests a tail
    · intro pos _
      have kp : 0 < k := pos (k,m) (by simp)
      cases k with
      | zero => omega
      | succ => simp [body,chain,occurrences]; omega

theorem ordinary (nf : redexes b = 0) (used : 0 < occurrences 0 b)
    (pos : ∀ a ∈ xs, 0 < a.1) (ne : xs ≠ []) :
    Three (NestPath.program b xs) ↔ Prepared b xs := by
  constructor
  · intro h
    obtain ⟨t,u,e,d,path⟩ := SelfSteps.expose h
    rw [still (t := .lam b) nf d] at path
    exact inputs nf used e path
  · intro h
    obtain ⟨ys,e,ok,keep⟩ := prepare h
    obtain ⟨c,w,l,r,nw,_⟩ := NestPath.rounds used ys ok
    exact ⟨_,c,w,.beta e (.refl _) (keep pos ne),l,r,nw⟩

private theorem expand_chain (used : 0 < occurrences 0 b) (k : Nat) :
    Develop (inst (chain d k d) (.lam b)) (expand b k (.lam b)) := by
  induction k with
  | zero => exact .refl _
  | succ k ih => exact .beta (.refl _) ih used

theorem nested (nf : redexes b = 0) (used : 0 < occurrences 0 b) :
    Three (SelfClient.nested b xs k) ↔ Prepared b xs ∧ Finishes b (.lam b) (k+1) := by
  constructor
  · intro h
    obtain ⟨t,u,e,r,path⟩ := SelfSteps.expose h
    rw [still (t := .lam b) nf r] at path
    unfold SelfClient.nestedBody at e
    generalize eq : body xs = f at e
    cases e with
    | beta =>
      have ne := spine (xs := xs) (by rw [eq]; exact .refl _) (.lam b)
      exact (ne _ rfl).elim
    | app left right =>
      subst f
      obtain ⟨prev,call⟩ := SelfSteps.split (spine left (.lam b)) path
      obtain ⟨v,prep,eqv⟩ := chain_read right (.lam b)
      unfold inst at eqv
      rw [eqv,still (t := .lam b) nf prep] at call
      obtain ⟨V,w,dev,last,nw⟩ := SelfSteps.read nf used call
      rw [still (t := .lam b) nf dev] at last
      exact ⟨inputs nf used left prev,w,last,nw⟩
  · rintro ⟨h,u,witness,norm⟩
    obtain ⟨ys,e,ok,_⟩ := prepare h
    obtain ⟨c,w,l,r,nw,neu⟩ := NestPath.rounds used ys ok
    have keep : 0 < occurrences 0 (SelfClient.nestedBody ys k) := by
      simp [SelfClient.nestedBody,chain,occurrences]; omega
    exact ⟨_,_,_,.beta (.app e (.refl _)) (.refl _) keep,.app l (expand_chain used (k+1)),
      .app r witness,NestDepth.make_app neu nw norm⟩

end FrontierResearch.Lowering.SelfPath
