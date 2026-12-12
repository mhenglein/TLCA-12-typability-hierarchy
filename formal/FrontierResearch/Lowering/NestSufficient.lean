import FrontierResearch.Lowering.NestDepth
/-!
The converse of BatchShape.limits for a normal input that is a used
lambda other than identity. When the inserted function calls its own
parameter, Limits forces that parameter's developed argument to be neutral.
-/
namespace FrontierResearch.Lowering.NestSufficient
open Problem5 Problem5.Omega
open Subject SingleRedex FixedOperator NormalHead
open BatchSpec (Active Limits Returns)
open UniformArrowOperand (calls)
open NestDepth (Neutral)

theorem quiet_rename (r : Nat → Nat) (no : ∀ i, r i = k → i = j)
    (quiet : calls j b = false) : calls k (rename r b) = false := by
  induction b generalizing j k r with
  | var => rfl
  | lam b ih =>
    apply ih (upRen r) (j := j+1) (k := k+1) _ quiet
    rintro (_|i) h
    · contradiction
    · exact congrArg Nat.succ (no i (Nat.succ.inj h))
  | app f a l m =>
    simp only [calls,Bool.or_eq_false_iff,decide_eq_false_iff_not,rename] at quiet ⊢
    refine ⟨⟨?_,l r no quiet.1.2⟩,m r no quiet.2⟩
    intro eq
    cases f with
    | app | lam => contradiction
    | var i => exact quiet.1.1 (congrArg Term.var (no i (Term.var.inj eq)))

private def Plain (v : Term) (i : Nat) (b : Term) :=
  Neutral b ∧ b ≠ .var i ∧ (Returns v → ¬ BatchSpec.Once i b)

/-- Outside a lambda, x or a call of x on a returning input, the
developed expression stays neutral. The index i follows x under binders. -/
private theorem go (b : Term) (nf : redexes b = 0) (lim : Limits v i b)
    (sel : s i = .lam a) (others : ∀ j, j ≠ i → Neutral (s j) ∧ redexes (s j) = 0)
    (nv : redexes a = 0) (use : 0 < occurrences 0 a) (ni : a ≠ .var 0)
    (pass : ¬ Active v → calls 0 a = false) (ret : ∀ c, a = .lam c → Returns v) :
    ∃ w, Develop (subst s b) w ∧ redexes w = 0 ∧ (Plain v i b → Neutral w) := by
  induction b generalizing i a s with
  | var j =>
    refine ⟨s j,.refl _,?_,fun p => (others j (fun h => p.2.1 (congrArg Term.var h))).1⟩
    by_cases e : j = i
    · rw [e,sel];exact nv
    · exact (others _ e).2
  | lam b ih =>
    have sub : lift s (i+1) = .lam (rename (upRen Nat.succ) a) := by simp [lift,sel,rename]
    have other : ∀ j, j ≠ i+1 → Neutral (lift s j) ∧ redexes (lift s j) = 0 := by
      rintro (_|j) ne
      · exact ⟨by intro c eq; contradiction,rfl⟩
      obtain ⟨h,n⟩ := others j (fun e => ne (congrArg Nat.succ e))
      refine ⟨?_,by simp [lift,VariableSpine.redexes_rename,n]⟩
      change Neutral (rename Nat.succ (s j))
      cases e : s j with
      | lam c => exact (h c e).elim
      | app | var => intro c eq; contradiction
    have n : rename (upRen Nat.succ) a ≠ .var 0 := by
      cases a with
      | app | lam => intro eq;contradiction
      | var k => cases k with
        | zero => exact (ni rfl).elim
        | succ => simp [rename,upRen]
    obtain ⟨w,d,h,_⟩ := ih (i := i+1) nf lim sub other
      (by rwa [VariableSpine.redexes_rename]) (by rwa [RelevantSupport.occurrences_upRen]) n
      (fun p => quiet_rename _ (by rintro (_|j) e;exact rfl;contradiction) (pass p))
      (by intro t eq;cases a with
          | lam c => exact ret c rfl
          | var | app => contradiction)
    exact ⟨_,.lam d,h,fun p => (p.1 _ rfl).elim⟩
  | app f u l r =>
    obtain ⟨ne,nf,nu⟩ := NestDepth.app_nf nf
    obtain ⟨df,da,one,cond⟩ := lim
    obtain ⟨t,d,h,neutral⟩ := r nu da sel others nv use ni pass ret
    by_cases eq : f = .var i
    · subst f
      have ok : calls 0 a = true → Neutral t :=
        fun hit => neutral (cond rfl (Classical.byContradiction (fun p => by
          rw [pass p] at hit;contradiction)))
      have step : Develop (subst s (.app (.var i) u)) (inst a t) := by
        simp only [subst,sel]; exact .beta (.refl a) d use
      refine ⟨_,step,(NestDepth.extend nv d h ok).2,?_⟩
      intro p
      cases a with
      | lam c => exact (p.2.2 (ret c rfl) ⟨u,rfl⟩).elim
      | app => intro c e; contradiction
      | var j => cases j with
        | zero => exact (ni rfl).elim
        | succ => intro c e;contradiction
    · obtain ⟨F,dd,hn,front⟩ := l nf df sel others nv use ni pass ret
      exact ⟨_,.app dd d,NestDepth.make_app (front ⟨ne,eq,one⟩) hn h,fun _ c e => by cases e⟩

theorem sufficient (nf : redexes b = 0) (nv : redexes a = 0)
    (use : 0 < occurrences 0 a) (ni : a ≠ .var 0) (lim : Limits (.lam a) 0 b) :
    BatchSpec.Ready b (.lam a) := by
  have other : ∀ j, j ≠ 0 → Neutral (one (.lam a) j) ∧ redexes (one (.lam a) j) = 0 := by
    rintro (_|j) ne
    · exact (ne rfl).elim
    · exact ⟨by intro c e;contradiction,rfl⟩
  obtain ⟨w,d,h,_⟩ := go b nf lim (s := one (.lam a)) (a := a) rfl other nv use ni
    (fun p => Bool.eq_false_iff.mpr (fun h => p ((BatchVisible.active_test nv).mpr h)))
    (by intro c e;subst a;trivial)
  exact ⟨nv,w,d,h⟩

theorem ready_iff (nf : redexes b = 0) (nv : redexes a = 0)
    (use : 0 < occurrences 0 a) (ni : a ≠ .var 0) :
    BatchSpec.Ready b (.lam a) ↔ Limits (.lam a) 0 b :=
  ⟨BatchShape.limits nf,sufficient nf nv use ni⟩

end FrontierResearch.Lowering.NestSufficient
