import FrontierResearch.Lowering.BatchSpec

/-! The identity probe is exactly the syntactic test for a normal body to
call its parameter. If the body calls it and the substituted term finishes
in one round, an input developing to a normal lambda must already be a
lambda at the start of that round. -/
namespace FrontierResearch.Lowering.BatchVisible

open Problem5 Problem5.Omega Subject SingleRedex FixedOperator
open BatchSpec (Active)
open UniformArrowOperand (calls)
open NormalHead (Develop)
open RoundPairTyping (dev_rename)

private def probe : Nat → Nat → Term
  | 0, 0 => Term.identity
  | 0, j+1 => .var j
  | _+1, 0 => .var 0
  | i+1, j+1 => rename Nat.succ (probe i j)

private theorem probe_lift (i : Nat) :
    lift (probe i) = probe (i+1) := by
  funext j
  cases j with
  | zero => rfl
  | succ j => rfl

private theorem probe_selected (i : Nat) : probe i i = Term.identity := by
  induction i with
  | zero => rfl
  | succ i ih =>
    simpa [probe, Term.identity, Subject.rename, upRen] using congrArg (rename Nat.succ) ih

private theorem probe_other (i j : Nat) (h : j ≠ i) :
    ∃ k, probe i j = .var k := by
  induction i generalizing j with
  | zero =>
    cases j with
    | zero => exact (h rfl).elim
    | succ j => exact ⟨j, rfl⟩
  | succ i ih =>
    cases j with
    | zero => exact ⟨0, rfl⟩
    | succ j =>
      have h' : j ≠ i := by simpa using h
      obtain ⟨k, hk⟩ := ih j h'
      exact ⟨k+1, by simp [probe, hk, Subject.rename]⟩

private theorem probe_normal (i j : Nat) : redexes (probe i j) = 0 := by
  by_cases h : j = i
  · subst j
    rw [probe_selected]
    rfl
  · obtain ⟨k, hk⟩ := probe_other i j h
    rw [hk]
    rfl

private theorem probe_zero : probe 0 = one Term.identity := by
  funext j
  cases j <;> rfl

private theorem app_nf (h : redexes (.app f a) = 0) :
    redexes f = 0 ∧ redexes a = 0 ∧ ∀ c, f ≠ .lam c := by
  change _ + redexes f + redexes a = 0 at h
  refine ⟨by omega, by omega, ?_⟩
  rintro c rfl
  change 1 + redexes (.lam c) + redexes a = 0 at h
  omega

private theorem redexes_app_var (i : Nat) (a : Term) :
    redexes (.app (.var i) a) = redexes a := by
  simp [redexes]
  rfl

private theorem redexes_app_lam (c a : Term) :
    redexes (.app (.lam c) a) = 1 + redexes (.lam c) + redexes a := by
  simp [redexes]
  rfl

private theorem redexes_app_app (f u a : Term) :
    redexes (.app (.app f u) a) = redexes (.app f u) + redexes a := by
  simp [redexes]
  rfl

private theorem probe_calls (i : Nat) (b : Term) (nf : redexes b = 0) :
    redexes (subst (probe i) b) = 0 ↔ calls i b = false := by
  induction b generalizing i with
  | var j =>
    have hn := probe_normal i j
    simpa [subst, calls] using hn
  | lam c ih =>
    have body_nf : redexes c = 0 := by simpa [redexes] using nf
    simpa [subst, redexes, calls, probe_lift] using ih (i := i+1) body_nf
  | app f a ihf iha =>
    obtain ⟨f_nf, a_nf, f_not_lam⟩ := app_nf nf
    cases f with
    | var j =>
      by_cases same : j = i
      · subst j
        change redexes (.app (probe i i) (subst (probe i) a)) = 0 ↔ _
        rw [probe_selected]
        rw [Term.identity,redexes_app_lam]
        simp [calls]
      · have hf := ihf (i := i) f_nf
        have ha := iha (i := i) a_nf
        obtain ⟨k, hk⟩ := probe_other i j same
        change redexes (.app (probe i j) (subst (probe i) a)) = 0 ↔ _
        rw [hk, redexes_app_var]
        simp [calls, same, ha]
    | lam c => exact (f_not_lam c rfl).elim
    | app f u =>
      have hf := ihf (i := i) f_nf
      have ha := iha (i := i) a_nf
      change redexes (.app (.app (subst (probe i) f) (subst (probe i) u))
        (subst (probe i) a)) = 0 ↔ _
      rw [redexes_app_app]
      change redexes (subst (probe i) (.app f u)) +
        redexes (subst (probe i) a) = 0 ↔ _
      simp [calls, hf, ha]

theorem active_test {b : Term} (nf : redexes b = 0) :
    Active (.lam b) ↔ calls 0 b = true := by
  change redexes (inst b Term.identity) ≠ 0 ↔ calls 0 b = true
  have hred : redexes (inst b Term.identity) = 0 ↔ calls 0 b = false := by
    rw [inst,← probe_zero]
    exact probe_calls 0 b nf
  constructor
  · intro hr
    by_cases hc : calls 0 b = true
    · exact hc
    · have hcfalse : calls 0 b = false := by
        cases hq : calls 0 b <;> simp_all
      exact (hr (hred.mpr hcfalse)).elim
  · intro hc hr
    have hcfalse : calls 0 b ≠ false := by
      cases hq : calls 0 b <;> simp_all
    exact hcfalse (hred.mp hr)

private theorem develop_no_beta {f a w : Term} (d : Develop (.app f a) w)
    (not_lam : ∀ c, f ≠ .lam c) :
    ∃ F A, Develop f F ∧ Develop a A ∧ w = .app F A := by
  cases d with
  | @app f F a A df da => exact ⟨F, A, df, da, rfl⟩
  | @beta c C u U dc du positive => exact (not_lam c rfl).elim

private theorem lift_nonlam (s : Nat → Term) (h : ∀ i c, s i ≠ .lam c) :
    ∀ i c, lift s i ≠ .lam c := by
  intro i c
  cases i with
  | zero => intro eq; cases eq
  | succ i =>
    intro eq
    change rename Nat.succ (s i) = .lam c at eq
    cases hs : s i with
    | var j => simp [hs, Subject.rename] at eq
    | app f a => simp [hs, Subject.rename] at eq
    | lam b => exact (h i b hs).elim

private theorem lift_dev (s t : Nat → Term) (h : ∀ i, Develop (s i) (t i)) :
    ∀ i, Develop (lift s i) (lift t i) := by
  intro i
  cases i with
  | zero => exact .var _
  | succ i => simpa [lift] using dev_rename (h i) Nat.succ

private theorem lift_normal (t : Nat → Term) (h : ∀ i, redexes (t i) = 0) :
    ∀ i, redexes (lift t i) = 0 := by
  intro i
  cases i with
  | zero => rfl
  | succ i => simpa [lift, VariableSpine.redexes_rename] using h i

private theorem replay_subst {b : Term} (s t : Nat → Term)
    (bnf : redexes b = 0) (s_nonlam : ∀ i c, s i ≠ .lam c)
    (arg_dev : ∀ i, Develop (s i) (t i))
    (t_nf : ∀ i, redexes (t i) = 0)
    {w : Term} (last : Develop (subst s b) w) (wnf : redexes w = 0) :
    w = subst t b := by
  induction b generalizing s t w with
  | var i =>
    have e1 := NormalHead.normalDevelopment_complete last wnf
    have e2 := NormalHead.normalDevelopment_complete (arg_dev i) (t_nf i)
    exact Option.some.inj (e1.symm.trans e2)
  | lam c ih =>
    have cnf : redexes c = 0 := by simpa [redexes] using bnf
    cases last with
    | @lam c C dc =>
      have Cnf : redexes C = 0 := by simpa [redexes] using wnf
      have e := ih (s := lift s) (t := lift t) (w := C) cnf
        (lift_nonlam s s_nonlam) (lift_dev s t arg_dev) (lift_normal t t_nf) dc Cnf
      simpa [subst] using congrArg Term.lam e
  | app f a ihf iha =>
    obtain ⟨f_nf, a_nf, f_not_lam⟩ := app_nf bnf
    have source_not_lam : ∀ c, subst s f ≠ .lam c := by
      cases f with
      | var i => exact s_nonlam i
      | lam c => exact (f_not_lam c rfl).elim
      | app f a => intro c eq; cases eq
    obtain ⟨F, A, df, da, endpoint⟩ :=
      develop_no_beta (by simpa [subst] using last) source_not_lam
    rw [endpoint] at wnf
    have parts := app_nf wnf
    have ef := ihf (s := s) (t := t) (w := F) f_nf s_nonlam arg_dev t_nf df parts.1
    have ea := iha (s := s) (t := t) (w := A) a_nf s_nonlam arg_dev t_nf da parts.2.1
    rw [endpoint, ef, ea]
    rfl

theorem visible {b V W w : Term} (nf : redexes b = 0)
    (act : Active (.lam b)) (step : Develop V W) (nv : redexes W = 0)
    (last : Develop (inst b V) w) (nw : redexes w = 0)
    (hw : ∃ c, W = .lam c) : ∃ c, V = .lam c := by
  apply Classical.byContradiction
  intro no
  have avoid : ∀ i c, one V i ≠ .lam c := by
    rintro (_ | i) c eq
    · exact no ⟨c,eq⟩
    · contradiction
  have maps : ∀ i, Develop (one V i) (one W i) := by
    rintro (_ | i)
    · exact step
    · exact .var _
  have normals : ∀ i, redexes (one W i) = 0 := by
    rintro (_ | i)
    · exact nv
    · rfl
  have normal_t : redexes (inst b W) = 0 := by
    have eq := replay_subst (one V) (one W) nf avoid maps normals last nw
    rw [inst,← eq,nw]
  obtain ⟨c, hc⟩ := hw
  have c_nf : redexes c = 0 := by simpa [hc, redexes] using nv
  have active_ne : redexes (inst b Term.identity) ≠ 0 := act
  have identity_nf : redexes (inst b Term.identity) = 0 :=
    (CriticalPositiveCall.identity_test b c c_nf).mp (by simpa [hc] using normal_t)
  exact active_ne identity_nf

end FrontierResearch.Lowering.BatchVisible
