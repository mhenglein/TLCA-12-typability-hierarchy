import FrontierResearch.Lowering.Sweep
import FrontierResearch.Lowering.RelevantSupport
import FrontierResearch.Lowering.ProbeSingleStep

/-! A successful path cannot pass through an erasing redex.
The local test constrains applications. An unused lambda that
stays unapplied is allowed. -/
namespace FrontierResearch.Lowering.SweepSafe

open Problem5 Subject SingleRedex FixedOperator RelevantSupport
open NormalHead (Develop)
open ProbeSingleStep (Hit)

private def Safe : Term → Prop
  | .var _ => True
  | .lam b => Safe b
  | .app f u =>
      Safe f ∧ Safe u ∧ ∀ b, f = .lam b → 0 < occurrences 0 b

private theorem safe_rename_reflect (m : Term) (r : Nat → Nat) :
    Safe (Subject.rename r m) → Safe m := by
  induction m generalizing r with
  | var => intro; trivial
  | lam b ih =>
    intro h
    change Safe (Subject.rename (upRen r) b) at h
    exact ih (upRen r) h
  | app f u ihf ihu =>
    intro h
    refine ⟨ihf r h.1, ihu r h.2.1, ?_⟩
    intro b eq
    have use := h.2.2 (Subject.rename (upRen r) b) (by
      simp [Subject.rename, eq])
    simpa only [RelevantSupport.occurrences_upRen] using use

private theorem safe_subst_reflect (b : Term) (s : Nat → Term) :
    Safe (Subject.subst s b) → Safe b := by
  induction b generalizing s with
  | var => intro; trivial
  | lam b ih =>
    intro h
    change Safe (Subject.subst (Subject.lift s) b) at h
    exact ih (Subject.lift s) h
  | app f u ihf ihu =>
    intro h
    change Safe (.app (Subject.subst s f) (Subject.subst s u)) at h
    refine ⟨ihf s h.1, ihu s h.2.1, ?_⟩
    intro b eq
    have use := h.2.2 (Subject.subst (Subject.lift s) b) (by
      simp [Subject.subst, eq])
    simpa only [RelevantSupport.occurrences_lift] using use

private theorem safe_subst (b : Term) (s : Nat → Term) :
    Safe (Subject.subst s b) →
      ∀ i, 0 < occurrences i b → Safe (s i) := by
  induction b generalizing s with
  | var j =>
    intro h i use
    by_cases eq : i = j
    · subst i
      simpa [Subject.subst] using h
    · simp [occurrences, eq] at use
  | lam b ih =>
    intro h i use
    change Safe (Subject.subst (Subject.lift s) b) at h
    have use' : 0 < occurrences (i + 1) b := by
      simpa only [occurrences] using use
    have copied := ih (Subject.lift s) h (i + 1) use'
    have shifted : Safe (Subject.rename Nat.succ (s i)) := by
      simpa only [Subject.lift] using copied
    exact safe_rename_reflect _ Nat.succ shifted
  | app f u ihf ihu =>
    intro h i use
    change Safe (.app (Subject.subst s f) (Subject.subst s u)) at h
    change 0 < occurrences i f + occurrences i u at use
    by_cases left : 0 < occurrences i f
    · exact ihf s h.1 i left
    · exact ihu s h.2.1 i (by omega)

private theorem safe_normal (m : Term) (nf : redexes m = 0) : Safe m := by
  induction m with
  | var => trivial
  | lam b ih =>
    exact ih (by simpa [redexes] using nf)
  | app f u ihf ihu =>
    obtain ⟨ne,fn,arg⟩ := NestDepth.app_nf nf
    exact ⟨ihf fn,ihu arg,fun b eq => (ne b eq).elim⟩

private theorem develop_zero (d : Develop m n) (i : Nat) :
    occurrences i m = 0 → occurrences i n = 0 := by
  induction d generalizing i with
  | var => intro h; exact h
  | lam _ ih =>
    intro h
    exact ih (i + 1) (by simpa only [occurrences] using h)
  | @app f F u U df du ih jh =>
    intro h
    have left : occurrences i f = 0 := by
      simp only [occurrences] at h ⊢
      omega
    have right : occurrences i u = 0 := by
      simp only [occurrences] at h ⊢
      omega
    simp only [occurrences, ih i left, jh i right]
  | @beta b B u U db du used ih jh =>
    intro h
    have body : occurrences (i + 1) b = 0 := by
      simp only [occurrences] at h ⊢
      omega
    have arg : occurrences i u = 0 := by
      simp only [occurrences] at h ⊢
      omega
    rw [RelevantSupport.occurrences_inst]
    rw [ih (i + 1) body, jh i arg]
    simp

private theorem develop_positive_back (d : Develop m n)
    (positive : 0 < occurrences i n) : 0 < occurrences i m := by
  apply Nat.pos_of_ne_zero
  intro zero
  have := develop_zero d i zero
  omega

private theorem safe_develop_back (d : Develop m n) :
    Safe n → Safe m := by
  induction d with
  | var => intro; trivial
  | lam d ih =>
    intro h
    exact ih h
  | @app f F u U df du ihf ihu =>
    intro h
    refine ⟨ihf h.1, ihu h.2.1, ?_⟩
    intro b eq
    cases eq
    cases df with
    | lam db =>
      have use := h.2.2 _ rfl
      exact develop_positive_back db use
  | @beta b B u U db du used ihb ihu =>
    intro h
    have bodySafe : Safe B := safe_subst_reflect B (Subject.one U) h
    have argSafe : Safe U := safe_subst B (Subject.one U) h 0 used
    have body := ihb bodySafe
    have arg := ihu (by simpa only [Subject.one] using argSafe)
    refine ⟨body, arg, ?_⟩
    intro c eq
    cases eq
    exact develop_positive_back db used

private theorem safe_hit (safe : Safe m) (h : Hit b u m n) :
    0 < occurrences 0 b := by
  induction h with
  | beta =>
    exact safe.2.2 _ rfl
  | lam h ih =>
    exact ih safe
  | left h ih =>
    exact ih safe.1
  | right h ih =>
    exact ih safe.2.1

private theorem path_safe (path : Sweep.Path k m w) (nf : redexes w = 0) :
    Safe m := by
  induction k generalizing m with
  | zero =>
    change m = w at path
    subst m
    exact safe_normal _ nf
  | succ k ih =>
    obtain ⟨n,d,rest⟩ := path
    exact safe_develop_back d (ih rest)

theorem positive (path : Sweep.Path k m w) (nf : redexes w = 0)
    (hit : Hit b u m n) : 0 < occurrences 0 b :=
  safe_hit (path_safe path nf) hit

private theorem hit_develop (h : Hit b u m n)
    (positive : 0 < occurrences 0 b) : Develop m n := by
  induction h with
  | beta => exact .beta (.refl _) (.refl _) positive
  | lam h ih => exact .lam ih
  | left h ih => exact .app ih (.refl _)
  | right h ih => exact .app (.refl _) ih

theorem factor (s : Subject.Step m n) :
    ∃ b u, Hit b u m n := by
  induction s with
  | beta => exact ⟨_,_,.beta⟩
  | lam s ih =>
    obtain ⟨b,u,h⟩ := ih
    exact ⟨b,u,.lam h⟩
  | left s ih =>
    obtain ⟨b,u,h⟩ := ih
    exact ⟨b,u,.left h⟩
  | right s ih =>
    obtain ⟨b,u,h⟩ := ih
    exact ⟨b,u,.right h⟩

theorem keep (path : Sweep.Path k m w) (nf : redexes w = 0)
    (s : Subject.Step m n) : Sweep.Path k n w := by
  obtain ⟨b,u,h⟩ := factor s
  have used := positive path nf h
  exact Sweep.strip path nf (hit_develop h used)

end FrontierResearch.Lowering.SweepSafe
