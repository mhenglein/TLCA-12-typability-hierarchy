import FrontierResearch.Lowering.RoundPairTyping

/-! A positive copy in the first development has a full normal
development of its own in the second. Follow its original position,
even if it occurs at the head of a newly contracted call. -/
namespace FrontierResearch.Lowering.RoundPairSupport
open RoundPairTyping
open Problem5 Problem5.Omega Subject SingleRedex FixedOperator
open FreeHeadLowering (bottom)
open UniformArrowOperand (calls)
open NormalHead (Develop)

private theorem call_map (m : Term) (r : Nat → Nat) (hit : calls i m = true) :
    calls (r i) (rename r m) = true := by
  induction m generalizing r i with
  | var => contradiction
  | lam b ih => exact ih (upRen r) (i := i+1) hit
  | app f u l a =>
    simp only [calls,Bool.or_eq_true,decide_eq_true_eq] at hit
    rcases hit with (rfl | h) | h
    · simp [rename,calls]
    · simp [rename,calls,l r h]
    · simp [rename,calls,a r h]

private theorem unshift_good (h : Good (extendTypes bottom e) (rename Nat.succ m)) : Good e m := by
  exact ⟨by simpa [VariableSpine.redexes_rename] using h.1,
    fun i used => h.2 (i+1) (call_map _ _ used)⟩

private theorem unshift_head (h : Head (extendTypes bottom e) (rename Nat.succ m)) :
    Head e m := by cases m <;> exact h

/-- Each inserted image that occurs in a good result is good itself.
Each inserted operator is allowed at the head of an application. -/
private theorem scan (c : Term) (h : Good e (subst s c)) :
    redexes c = 0 ∧ (∀ i, 0 < occurrences i c → Good e (s i)) ∧
      ∀ i, calls i c = true → Head e (s i) := by
  induction c generalizing e s with
  | var j =>
    refine ⟨rfl,?_,by simp [calls]⟩
    intro i pos
    by_cases eq : i = j
    · subst j; exact h
    simp [occurrences,eq] at pos
  | lam b ih =>
    obtain ⟨nb,safe,ok⟩ := ih (s := lift s) (good_lam h)
    exact ⟨nb,fun i use => unshift_good (safe (i+1) use),
      fun i use => unshift_head (ok (i+1) use)⟩
  | app f u l a =>
    obtain ⟨hf,hu,head⟩ := good_app h
    obtain ⟨nf,sf,ofn⟩ := l hf
    obtain ⟨nu,su,oa⟩ := a hu
    refine ⟨?_,?_,?_⟩
    · cases f with
      | lam => contradiction
      | var | app => unfold redexes; rw [nf,nu]; rfl
    · intro i pos
      change 0 < occurrences i f + occurrences i u at pos
      by_cases yes : 0 < occurrences i f
      · exact sf i yes
      · exact su i (by omega)
    · intro i use
      simp only [calls,Bool.or_eq_true,decide_eq_true_eq] at use
      rcases use with (rfl | call) | call
      · exact head
      · exact ofn i call
      · exact oa i call

theorem good_beta (h : Good e (inst c a)) (used : 0 < occurrences 0 c) :
    Good (extendTypes bottom e) c ∧ Good e a ∧ (calls 0 c = true → Head e a) := by
  obtain ⟨nf,safe,op⟩ := scan c (s := one a) h
  refine ⟨⟨nf,?_⟩,safe 0 used,op 0⟩
  rintro (_ | i) call
  · rfl
  · exact op (i+1) call

private def Safe (e : Nat → Ty) (m : Term) : Prop :=
  ∃ w, Develop m w ∧ Good e w

/-- Drop the extra binder, then shift back. Both normal images of
the shifted term must agree by completeness of normalDevelopment. -/
private theorem safe_rename_reflect (h : Safe (extendTypes bottom e)
    (rename Nat.succ m)) : Safe e m := by
  obtain ⟨w,d,good⟩ := h
  have cancel : rename Nat.pred (rename Nat.succ m) = m := by
    rw [← VariableSpine.subst_vars _ Nat.pred,TermCandidates.subst_rename]
    exact (VariableSpine.subst_vars m id).trans (rename_id m)
  have below := dev_rename d Nat.pred
  rw [cancel] at below
  have back := dev_rename below Nat.succ
  have norm : redexes (rename Nat.succ (rename Nat.pred w)) = 0 := by
    simpa only [VariableSpine.redexes_rename] using good.1
  have eq := Option.some.inj ((NormalHead.normalDevelopment_complete back norm).symm.trans
    (NormalHead.normalDevelopment_complete d good.1))
  exact ⟨_,below,unshift_good (by rwa [eq])⟩

private theorem good_lam_back (h : Good (extendTypes bottom e) c) :
    Good e (.lam c) := ⟨h.1,fun i hit => h.2 (i+1) hit⟩

private theorem safe_app
    (h : Safe e (.app f u)) : Safe e f ∧ Safe e u := by
  obtain ⟨w,d,good⟩ := h
  cases d with
  | app df du =>
    exact ⟨⟨_,df,(good_app good).1⟩,⟨_,du,(good_app good).2.1⟩⟩
  | @beta c C a A db da positive =>
    obtain ⟨bodyGood,argGood,_⟩ := good_beta good positive
    exact ⟨⟨_,.lam db,good_lam_back bodyGood⟩,⟨_,da,argGood⟩⟩

private theorem safe_subst
    (b : Term) (s : Nat → Term) (e : Nat → Ty)
    (h : Safe e (subst s b)) :
    ∀ i, 0 < occurrences i b → Safe e (s i) := by
  induction b generalizing s e with
  | var j =>
    intro i used
    by_cases eq : i = j
    · subst i
      simpa [subst] using h
    · simp [occurrences,eq] at used
  | lam b ih =>
    intro i used
    obtain ⟨w,d,good⟩ := h
    cases d with
    | lam db =>
      have body : Safe (extendTypes bottom e) (subst (lift s) b) :=
        ⟨_,db,good_lam good⟩
      have used' : 0 < occurrences (i+1) b := by
        simpa [occurrences] using used
      have copied := ih (s := lift s) (e := extendTypes bottom e)
        body (i := i+1) used'
      have shifted : Safe (extendTypes bottom e)
          (rename (Nat.succ) (s i)) := by
        simpa [lift] using copied
      exact safe_rename_reflect shifted
  | app f u ihf ihu =>
    intro i used
    obtain ⟨w,d,good⟩ := h
    change Develop (.app (subst s f) (subst s u)) w at d
    have parts := safe_app ⟨w,d,good⟩
    change 0 < occurrences i f + occurrences i u at used
    by_cases left : 0 < occurrences i f
    · exact ihf (s := s) (e := e) parts.1 i left
    · have right : 0 < occurrences i u := by omega
      exact ihu (s := s) (e := e) parts.2 i right

/-- A positive first-round copy has a normal, good second-round image. -/
theorem support
    (e : Nat → Ty) (used : 0 < occurrences 0 B)
    (dev : Develop (inst B U) W) (h : Good e W) :
    ∃ V, Develop U V ∧ Good e V := by
  have safe : Safe e (inst B U) := ⟨W,dev,h⟩
  have copied := safe_subst B (one U) e safe 0 used
  simpa [Safe,inst,one] using copied

end FrontierResearch.Lowering.RoundPairSupport
