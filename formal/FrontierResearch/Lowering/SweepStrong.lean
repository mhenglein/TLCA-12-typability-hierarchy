import FrontierResearch.Lowering.SweepSafe

/-! Strong normalization pulls back over a non-erasing development.
A step not consumed by the development leaves a nonempty residual.
A consumed step lowers a count that charges the argument once for
each surviving copy. No typing of either term is required. -/
namespace FrontierResearch.Lowering.SweepStrong
open Problem5 Subject SingleRedex FixedOperator NormalHead
open RelevantSupport (weight occurrences_lift occurrences_upRen weight_inst)
open ProbeSingleStep (Hit)
open TermCandidates (Strong subst_step)

/-- The count is a measure on the derivation, not the number of rounds. -/
private inductive Count : Term → Term → Nat → Prop where
  | var (i : Nat) : Count (.var i) (.var i) 0
  | lam : Count b B c → Count (.lam b) (.lam B) c
  | app : Count f F c → Count a A d → Count (.app f a) (.app F A) (c+d)
  | beta : Count b B c → Count a A d → 0 < occurrences 0 B →
      Count (.app (.lam b) a) (inst B A) (c + d * occurrences 0 B + 1)

private theorem counted (h : Develop m n) : ∃ c, Count m n c := by
  induction h with
  | var => exact ⟨_,.var _⟩
  | lam _ ih => exact ⟨_,.lam ih.choose_spec⟩
  | app _ _ l r => exact ⟨_,.app l.choose_spec r.choose_spec⟩
  | beta _ _ use l r => exact ⟨_,.beta l.choose_spec r.choose_spec use⟩

private theorem dev (h : Count m n c) : Develop m n := by
  induction h with
  | var => exact .var _
  | lam _ ih => exact .lam ih
  | app _ _ l r => exact .app l r
  | beta _ _ pos l r => exact .beta l r pos

private theorem ren (h : Count m n c) (r : Nat → Nat) :
    Count (rename r m) (rename r n) c := by
  induction h generalizing r with
  | var => exact .var _
  | lam _ ih => exact .lam (ih _)
  | app _ _ l u => exact .app (l _) (u _)
  | @beta b B _ a A _ _ _ pos l u =>
    have eq : rename r (inst B A) = inst (rename (upRen r) B) (rename r A) := by
      simp only [inst,TermCandidates.rename_subst,TermCandidates.subst_rename]
      congr 1
      funext i
      cases i <;> rfl
    rw [eq,← occurrences_upRen B r]
    exact .beta (l _) (u _) (by rwa [occurrences_upRen])

private theorem comp (b u : Term) (s : Nat → Term) :
    subst s (inst b u) = inst (subst (lift s) b) (subst s u) := by
  simp only [inst, TermCandidates.subst_subst]
  congr 1
  funext i
  cases i with
  | zero => rfl
  | succ i =>
    simp only [one,subst,lift,TermCandidates.subst_rename]
    exact ((VariableSpine.subst_vars (s i) id).trans (rename_id _)).symm

private theorem under (h : ∀ i, Count (s i) (t i) (v i)) :
    ∀ i, Count (lift s i) (lift t i) (weight v (.lam (.var i))) := by
  rintro (_|i)
  · exact .var _
  · exact ren (h i) Nat.succ

private theorem simultaneous (h : Count m n c) (maps : ∀ i, Count (s i) (t i) (v i)) :
    Count (subst s m) (subst t n) (c + weight v n) := by
  induction h generalizing s t v with
  | var i => rw [Nat.zero_add]; exact maps i
  | lam _ ih => exact .lam (ih (under maps))
  | @app f F c a A d _ _ l r =>
    rw [weight, Nat.add_add_add_comm]
    exact .app (l maps) (r maps)
  | @beta b B c a A d _ _ use l r =>
    rw [comp,weight_inst]
    have e := Count.beta (l (under maps)) (r maps) (by rwa [occurrences_lift])
    change Count _ _ (c + weight v (.lam B) + (d + weight v A) *
      occurrences 0 (subst (lift t) B) + 1) at e
    rw [occurrences_lift,Nat.add_mul] at e
    rw [show c + d * occurrences 0 B + 1 + (weight v (.lam B) + weight v A * occurrences 0 B)
      = c + weight v (.lam B) + (d * occurrences 0 B + weight v A * occurrences 0 B) + 1 by omega]
    exact e

private theorem plug (l : Count b B c) (r : Count a A d) :
    Count (inst b a) (inst B A) (c + d * occurrences 0 B) := by
  rw [← RelevantSupport.weight_at]
  apply simultaneous l (s := one a) (t := one A)
  rintro (_|i)
  · exact r
  · exact .var _

/-- At least one ordinary step. The endpoints may be syntactically equal. -/
private inductive More : Term → Term → Prop where
  | step : Step m n → More m n
  | trans : More m n → More n z → More m z

private theorem More.map (p : More m n) (f : Term → Term)
    (h : ∀ {x y}, Step x y → Step (f x) (f y)) : More (f m) (f n) := by
  induction p with
  | step s => exact .step (h s)
  | trans _ _ l r => exact .trans l r

private theorem More.left (h : More m n) : More (.app m u) (.app n u) :=
  h.map (fun x => .app x u) Step.left

private theorem More.right (h : More m n) : More (.app f m) (.app f n) :=
  h.map (Term.app _) Step.right

private theorem More.lam (h : More m n) : More (.lam m) (.lam n) :=
  h.map Term.lam Step.lam

private theorem More.ren (p : More m n) : More (rename Nat.succ m) (rename Nat.succ n) := by
  simpa only [VariableSpine.subst_vars] using
    p.map (subst (fun i => .var (Nat.succ i))) (fun h => subst_step h _)

/-- Every surviving copy of a moving variable can take its steps.
Tracking the used position also handles loops, where equality alone
does not say whether a contraction took place. -/
private theorem copies (b : Term) (maps : ∀ i, s i = t i ∨ More (s i) (t i)) :
    (subst s b = subst t b ∨ More (subst s b) (subst t b)) ∧
    ∀ i, 0 < occurrences i b → More (s i) (t i) → More (subst s b) (subst t b) := by
  induction b generalizing s t with
  | var j =>
    refine ⟨maps j,?_⟩
    intro i pos h
    by_cases eq : i = j
    · subst j; exact h
    simp [occurrences,eq] at pos
  | lam b ih =>
    have under : ∀ i, lift s i = lift t i ∨ More (lift s i) (lift t i) := by
      rintro (_|i)
      · exact .inl rfl
      rcases maps i with eq|p
      · exact .inl (congrArg (rename Nat.succ) eq)
      · exact .inr p.ren
    obtain ⟨h,k⟩ := ih under
    exact ⟨h.imp (congrArg Term.lam) More.lam,fun i pos p => (k (i+1) pos p.ren).lam⟩
  | app f a l r =>
    obtain ⟨hf,pf⟩ := l maps
    obtain ⟨ha,pa⟩ := r maps
    have left : More (subst s f) (subst t f) → More (subst s (.app f a)) (subst t (.app f a)) := by
      intro h
      simp only [subst]
      rcases ha with eq|p
      · rw [eq]; exact h.left
      · exact h.left.trans p.right
    have right : More (subst s a) (subst t a) → More (subst s (.app f a)) (subst t (.app f a)) := by
      intro h
      simp only [subst]
      rcases hf with eq|p
      · rw [eq]; exact h.right
      · exact p.left.trans h.right
    constructor
    · rcases hf with x|p
      · rcases ha with y|q
        · left; simp only [subst,x,y]
        · exact .inr (right q)
      · exact .inr (left p)
    · intro i pos p
      simp only [occurrences] at pos
      by_cases h : 0 < occurrences i f
      · exact left (pf i h p)
      · exact right (pa i (by omega) p)

private theorem copy (pos : 0 < occurrences 0 b) (p : More a A) :
    More (inst b a) (inst b A) := by
  apply (copies b (s := one a) (t := one A) ?_).2 0 pos p
  rintro (_|i)
  · exact .inr p
  · exact .inl rfl

/-- If the step was selected, its counted work is gone. Otherwise
at least one ordinary contraction survives on the far side. -/
private theorem cross (h : Count m n c) (s : Hit x v m z) (pos : 0 < occurrences 0 x) :
    ∃ w d, Count z w d ∧ ((n = w ∧ d < c) ∨ (More n w ∧ Develop n w)) := by
  induction h generalizing z with
  | var => cases s
  | lam _ ih =>
    cases s with
    | lam a =>
      obtain ⟨w,d,h,alt⟩ := ih a
      refine ⟨_,_,.lam h,?_⟩
      rcases alt with ⟨rfl,less⟩|⟨p,u⟩
      · exact .inl ⟨rfl,less⟩
      · exact .inr ⟨p.lam,.lam u⟩
  | app fn arg l r =>
    cases s with
    | beta =>
      cases fn with
      | lam body =>
        have used := Nat.lt_of_lt_of_le pos (Sweep.grows (dev body) 0)
        exact ⟨_,_,plug body arg,.inr ⟨.step (.beta _ _),.beta (.refl _) (.refl _) used⟩⟩
    | left a =>
      obtain ⟨w,d,h,alt⟩ := l a
      refine ⟨_,_,.app h arg,?_⟩
      rcases alt with ⟨rfl,less⟩|⟨p,u⟩
      · exact .inl ⟨rfl,by omega⟩
      · exact .inr ⟨p.left,.app u (.refl _)⟩
    | right a =>
      obtain ⟨w,d,h,alt⟩ := r a
      refine ⟨_,_,.app fn h,?_⟩
      rcases alt with ⟨rfl,less⟩|⟨p,u⟩
      · exact .inl ⟨rfl,by omega⟩
      · exact .inr ⟨p.right,.app (.refl _) u⟩
  | @beta b B c a A d fn arg used l r =>
    cases s with
    | beta => exact ⟨_,_,plug fn arg,.inl ⟨rfl,Nat.lt_succ_self _⟩⟩
    | left op =>
      cases op with
      | lam t =>
        obtain ⟨w,e,h,alt⟩ := l t
        rcases alt with ⟨rfl,less⟩|⟨p,u⟩
        · exact ⟨_,_,.beta h arg used,.inl ⟨rfl,by omega⟩⟩
        · have keep := Nat.lt_of_lt_of_le used (Sweep.grows u 0)
          exact ⟨_,_,.beta h arg keep,.inr ⟨p.map (subst (one A)) (fun s => subst_step s _),
            SelfSteps.plug u (.refl _)⟩⟩
    | right t =>
      obtain ⟨w,e,h,alt⟩ := r t
      refine ⟨_,_,.beta fn h used,?_⟩
      rcases alt with ⟨rfl,less⟩|⟨p,u⟩
      · have lt := Nat.mul_lt_mul_of_pos_right less used
        exact .inl ⟨rfl,by omega⟩
      · exact .inr ⟨copy used p,SelfSteps.plug (.refl _) u⟩

private theorem More.first (p : More m n) : ∃ z, Step m z ∧ (z = n ∨ More z n) := by
  induction p with
  | step s => exact ⟨_,s,.inl rfl⟩
  | trans _ b l _ =>
    obtain ⟨z,s,h⟩ := l
    refine ⟨_,s,.inr ?_⟩
    rcases h with rfl|r
    · exact b
    · exact .trans r b

private theorem longer (h : Strong n) : Acc (fun y x => More x y) n := by
  induction h with
  | intro n _ ih =>
    constructor
    intro m p
    obtain ⟨z,s,t⟩ := More.first p
    rcases t with rfl|r
    · exact ih _ s
    · exact (ih _ s).inv r

private theorem pull (nf : redexes w = 0) (path : Sweep.Path k n w)
    (sn : Acc (fun y x => More x y) n) (h : Count m n c) : Strong m := by
  induction sn generalizing c m with
  | intro n _ outer =>
    induction c using Nat.strongRecOn generalizing m with
    | ind c inner =>
      constructor
      intro z s
      obtain ⟨b,a,hit⟩ := SweepSafe.factor s
      have pos := SweepSafe.positive (k := k+1) ⟨n,dev h,path⟩ nf hit
      obtain ⟨u,d,r,alt⟩ := cross h hit pos
      rcases alt with ⟨rfl,less⟩|⟨p,e⟩
      · exact inner d less r
      · exact outer u p (Sweep.strip path nf e) r

private theorem normal (nf : redexes m = 0) : Strong m := by
  suffices stop : ∀ {n}, Step m n → False from .intro _ (fun _ s => (stop s).elim)
  induction m with
  | var => intro n s; cases s
  | lam b ih => intro n s; cases s with | lam body => exact ih nf body
  | app f a l r =>
    obtain ⟨ne,fn,arg⟩ := NestDepth.app_nf nf
    intro n s
    cases s with
    | beta => exact ne _ rfl
    | left h => exact l fn h
    | right h => exact r arg h

/-- One finite non-erasing path to a fully normal endpoint implies
termination of every ordinary beta reduction sequence. -/
theorem strong (path : Sweep.Path k m w) (nf : redexes w = 0) : Strong m := by
  induction k generalizing m with
  | zero =>
    change m = w at path
    subst m
    exact normal nf
  | succ k ih =>
    obtain ⟨n,d,t⟩ := path
    obtain ⟨c,h⟩ := counted d
    exact pull nf t (longer (ih t)) h

end FrontierResearch.Lowering.SweepStrong
