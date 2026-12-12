import FrontierResearch.Lowering.ProbeSingleDevelop
import FrontierResearch.Lowering.RelevantSupport

namespace FrontierResearch.Lowering.CriticalPositiveBody

/-! A positive second contraction cannot be the fresh-call obstruction when the
body already contains a redex and its substituted contractum has exactly one.
The unique redex can be pulled back through substitution, then the two
positive contractions form one `Develop` certificate for C147. -/

open Problem5 Problem5.Omega Subject SingleRedex FixedOperator
open RelevantSupport
open ProbeSingleStep
open NormalHead (Develop)

private theorem redexes_nonlam (f u : Term) (h : ∀ b, f ≠ .lam b) :
    redexes (.app f u) = redexes f + redexes u := by
  cases f <;> simp [redexes] at *
  all_goals rfl

private theorem redexes_app_left (f u : Term) :
    redexes f ≤ redexes (.app f u) := by
  cases f with
  | var i => rw [redexes_nonlam _ _ (by intro b eq; cases eq), redexes.eq_1]; omega
  | lam b => change redexes (.lam b) ≤ 1 + redexes (.lam b) + redexes u; omega
  | app f v =>
    have h := redexes_nonlam (.app f v) u (by intro b eq; simp_all)
    rw [h]
    omega

private theorem redexes_app_right (f u : Term) :
    redexes u ≤ redexes (.app f u) := by
  cases f with
  | var i => rw [redexes_nonlam _ _ (by intro b eq; cases eq), redexes.eq_1]; omega
  | lam b => change redexes u ≤ 1 + redexes (.lam b) + redexes u; omega
  | app f v =>
    have h := redexes_nonlam (.app f v) u (by intro b eq; simp_all)
    rw [h]
    omega

private theorem redexes_app_var (i : Nat) (u : Term) :
    redexes (.app (.var i) u) = redexes u := by
  rw [redexes_nonlam _ _ (by intro b eq; cases eq), redexes.eq_1]
  omega

private theorem redexes_app_app (f v u : Term) :
    redexes (.app (.app f v) u) = redexes (.app f v) + redexes u := by
  exact redexes_nonlam _ _ (by intro b eq; cases eq)

private theorem lam_redexes (b : Term) (h : redexes b = 0) :
    redexes (.lam b) = 0 := by
  change redexes b = 0
  exact h

private theorem hit_source_positive (h : Hit b v m n) : 0 < redexes m := by
  induction h with
  | beta => unfold redexes; change 0 < 1 + redexes _ + redexes _; omega
  | lam _ ih => unfold redexes; exact ih
  | left _ ih => exact Nat.lt_of_lt_of_le ih (redexes_app_left _ _)
  | right _ ih => exact Nat.lt_of_lt_of_le ih (redexes_app_right _ _)

private theorem no_hit (h : Hit b v m n) (normal : redexes m = 0) : False := by
  have positive := hit_source_positive h
  omega

private theorem hit_of_positive (m : Term) (positive : 0 < redexes m) :
    ∃ b v n, Hit b v m n := by
  induction m with
  | var => simp [redexes] at positive
  | lam m ih =>
    obtain ⟨b,v,n,h⟩ := ih (by simpa [redexes] using positive)
    exact ⟨b,v,_,.lam h⟩
  | app f u ihf ihu =>
    cases f with
    | lam b => exact ⟨b,u,_,.beta⟩
    | var i =>
      rw [redexes_app_var] at positive
      obtain ⟨b,v,n,h⟩ := ihu positive
      exact ⟨b,v,_,.right h⟩
    | app f v =>
      rw [redexes_app_app] at positive
      by_cases hf : 0 < redexes (.app f v)
      · obtain ⟨b',v',n,h⟩ := ihf hf
        exact ⟨b',v',_,.left h⟩
      · obtain ⟨b',v',n,h⟩ := ihu (by omega)
        exact ⟨b',v',_,.right h⟩

private theorem hit_unique (h₁ : Hit b v m n) (h₂ : Hit c a m w)
    (one : redexes m = 1) : b = c ∧ v = a ∧ n = w := by
  induction m generalizing b v c a n w with
  | var => cases h₁
  | lam m ih =>
    cases h₁ with
    | lam h₁ =>
      cases h₂ with
      | lam h₂ =>
        obtain ⟨hb,hv,hn⟩ := ih h₁ h₂ (by simpa [redexes] using one)
        exact ⟨hb,hv,congrArg Term.lam hn⟩
  | app f u ihf ihu =>
    cases f with
    | lam q =>
      have qn : redexes q = 0 := by
        change 1 + redexes q + redexes u = 1 at one
        omega
      have un : redexes u = 0 := by
        change 1 + redexes q + redexes u = 1 at one
        omega
      cases h₁ with
      | beta =>
        cases h₂ with
        | beta => exact ⟨rfl,rfl,rfl⟩
        | left h₂ => exact (no_hit h₂ (lam_redexes _ qn)).elim
        | right h₂ => exact (no_hit h₂ un).elim
      | left h₁ => exact (no_hit h₁ (lam_redexes _ qn)).elim
      | right h₁ => exact (no_hit h₁ un).elim
    | var i =>
      have split : redexes (.var i) + redexes u = 1 := by
        rw [redexes.eq_1]
        exact one
      cases h₁ with
      | left h₁ => exact (no_hit h₁ (by rfl)).elim
      | right h₁ =>
        have hi : redexes (.var i) = 0 := redexes.eq_1 _
        have hu : redexes u = 1 := by omega
        cases h₂ with
        | left h₂ => exact (no_hit h₂ hi).elim
        | right h₂ =>
          obtain ⟨hb,hv,hn⟩ := ihu h₁ h₂ hu
          exact ⟨hb,hv,congrArg (fun z => Term.app (.var i) z) hn⟩
    | app f' v' =>
      have split : redexes (.app f' v') + redexes u = 1 := by
        rw [redexes_app_app] at one
        exact one
      cases h₁ with
      | left h₁ =>
        have hf : redexes (.app f' v') = 1 := by
          have hp := hit_source_positive h₁
          omega
        have hu : redexes u = 0 := by
          have hp := hit_source_positive h₁
          omega
        cases h₂ with
        | left h₂ =>
          obtain ⟨hb,hv,hn⟩ := ihf h₁ h₂ hf
          exact ⟨hb,hv,congrArg (fun z => Term.app z u) hn⟩
        | right h₂ => exact (no_hit h₂ hu).elim
      | right h₁ =>
        have hu : redexes u = 1 := by
          have hp := hit_source_positive h₁
          omega
        have hf : redexes (.app f' v') = 0 := by
          have hp := hit_source_positive h₁
          omega
        cases h₂ with
        | left h₂ => exact (no_hit h₂ hf).elim
        | right h₂ =>
          obtain ⟨hb,hv,hn⟩ := ihu h₁ h₂ hu
          exact ⟨hb,hv,congrArg (fun z => Term.app (.app f' v') z) hn⟩

private def liftN : Nat → (Nat → Term) → Nat → Term
  | 0, s => s
  | k + 1, s => lift (liftN k s)

private theorem subst_inst (b u : Term) (s : Nat → Term) :
    subst s (inst b u) = inst (subst (lift s) b) (subst s u) := by
  simp only [inst, TermCandidates.subst_subst]
  congr 1
  funext i
  cases i with
  | zero => rfl
  | succ i =>
    simp only [one,subst,lift,TermCandidates.subst_rename]
    exact ((VariableSpine.subst_vars (s i) id).trans (rename_id _)).symm

private theorem liftN_succ (k : Nat) (s : Nat → Term) :
    liftN k (lift s) = liftN (k + 1) s := by
  induction k with
  | zero => rfl
  | succ k ih => simp [liftN, ih]

private theorem hit_subst (h : Hit b v m n) (s : Nat → Term) :
    ∃ k B V, Hit B V (subst s m) (subst s n) ∧
      B = subst (lift (liftN k s)) b ∧ V = subst (liftN k s) v := by
  induction h generalizing s with
  | beta =>
    refine ⟨0, subst (lift s) b, subst s v, ?_, rfl, rfl⟩
    rw [subst_inst]
    exact .beta
  | lam h ih =>
    obtain ⟨k,B,V,hstep,hB,hV⟩ := ih (s := lift s)
    refine ⟨k + 1,B,V,?_,?_,?_⟩
    · simpa only [subst] using Hit.lam hstep
    · simpa only [liftN_succ] using hB
    · simpa only [liftN_succ] using hV
  | left h ih =>
    obtain ⟨k,B,V,hstep,hB,hV⟩ := ih (s := s)
    exact ⟨k,B,V,by simpa only [subst] using Hit.left hstep,hB,hV⟩
  | right h ih =>
    obtain ⟨k,B,V,hstep,hB,hV⟩ := ih (s := s)
    exact ⟨k,B,V,by simpa only [subst] using Hit.right hstep,hB,hV⟩

private theorem hit_preserves_occurrence (h : Hit b v m n)
    (positive : 0 < occurrences 0 b) :
    ∀ i, 0 < occurrences i m → 0 < occurrences i n := by
  induction h with
  | beta =>
    intro i source
    have source' : 0 < occurrences (i + 1) b + occurrences i v := by
      simpa only [occurrences] using source
    rw [RelevantSupport.occurrences_inst]
    by_cases noArg : occurrences i v = 0
    · have bodyUse : 0 < occurrences (i + 1) b := by omega
      omega
    · have argUse : 0 < occurrences i v := Nat.pos_of_ne_zero noArg
      have product : 0 < occurrences i v * occurrences 0 b :=
        Nat.mul_pos argUse positive
      omega
  | lam h ih =>
    intro i source
    change 0 < occurrences (i + 1) _ at source
    have target := ih (i + 1) source
    simpa only [occurrences] using target
  | @left f g u h ih =>
    intro i source
    have source' : 0 < occurrences i f + occurrences i u := by
      simpa only [occurrences] using source
    by_cases use : 0 < occurrences i f
    · have target := ih i use
      simp only [occurrences] at target ⊢
      omega
    · have use' : 0 < occurrences i u := by omega
      simp only [occurrences] at use' ⊢
      omega
  | @right u w f h ih =>
    intro i source
    have source' : 0 < occurrences i f + occurrences i u := by
      simpa only [occurrences] using source
    by_cases use : 0 < occurrences i u
    · have target := ih i use
      simp only [occurrences] at target ⊢
      omega
    · have use' : 0 < occurrences i f := by omega
      simp only [occurrences] at source ⊢
      omega

private theorem hit_develop (h : Hit b v m n)
    (positive : 0 < occurrences 0 b) : Develop m n := by
  induction h with
  | beta => exact .beta (.refl _) (.refl _) positive
  | lam _ ih => exact .lam ih
  | left _ ih => exact .app ih (.refl _)
  | right _ ih => exact .app (.refl _) ih

/-- The #179 positive-body case is already covered by one non-erasing
parallel development. No separate normality assumption on `u` is needed. -/
theorem existing (used : 0 < occurrences 0 b) (old : 0 < redexes b)
    (oneRedex : redexes (inst b u) = 1)
    (t : Hit c a (inst b u) w) (use : 0 < occurrences 0 c)
    (nf : redexes w = 0) :
    F1.Typable (.app (.lam b) u) := by
  obtain ⟨d,v,B,hb⟩ := hit_of_positive b old
  obtain ⟨k,C,V,ht,hC,hV⟩ := hit_subst hb (one u)
  have ht' : Hit C V (inst b u) (subst (one u) B) := by
    simpa only [inst] using ht
  obtain ⟨bodyEq,_,endpointEq⟩ := hit_unique ht' t oneRedex
  have mappedUse : 0 < occurrences 0 C := by
    simpa [bodyEq] using use
  have bodyUse' : 0 < occurrences 0 (subst (lift (liftN k (one u))) d) := by
    simpa [hC] using mappedUse
  have bodyUse : 0 < occurrences 0 d := by
    rw [RelevantSupport.occurrences_lift] at bodyUse'
    exact bodyUse'
  have outerUse : 0 < occurrences 0 B :=
    hit_preserves_occurrence hb bodyUse 0 used
  have development : Develop (.app (.lam b) u) (inst B u) :=
    .beta (hit_develop hb bodyUse) (.refl _) outerUse
  have endpoint : inst B u = w := by
    simpa [inst] using endpointEq
  have developmentW : Develop (.app (.lam b) u) w := by
    rw [← endpoint]
    exact development
  exact NormalHead.develop_to_normal_typable developmentW nf

end FrontierResearch.Lowering.CriticalPositiveBody
