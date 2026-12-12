import DepthNote
/-!
Alternative proof for #193. From formal/ after building FrontierResearch.Lowering.Nest,
use a temporary copy of the preceding depth note to provide the local module.

    d=$(mktemp -d)
    cp ../notes/2026-12-12-nest-path.lean "$d/DepthNote.lean"
    lake env lean -R "$d" -o .lake/build/lib/lean/DepthNote.olean "$d/DepthNote.lean"
    lake env lean -t 0 ../notes/2026-12-12-nest-sufficient.lean
-/

namespace NestSufficient

open FrontierResearch FrontierResearch.Problem5 FrontierResearch.Problem5.Omega
open FrontierResearch.Lowering Subject SingleRedex FixedOperator NormalHead
open CriticalDemands (context)
open FreeHeadLowering (bottom)
open UniformArrowOperand (calls)
open BatchSpec (Active Returns Limits Once)
open NestDepth (Neutral)

private def Exception (v : Term) (i : Nat) : Term → Prop
  | .var j => j = i
  | .lam _ => True
  | .app f _ => f = .var i ∧ Returns v

private theorem active_shift (q : Term) :
    Active (.lam (rename (upRen Nat.succ) q)) ↔ Active (.lam q) := by
  change redexes (inst (rename (upRen Nat.succ) q) Term.identity) ≠ 0 ↔
    redexes (inst q Term.identity) ≠ 0
  have eq : rename Nat.succ (inst q Term.identity) =
      inst (rename (upRen Nat.succ) q) Term.identity := by
    simp only [inst, TermCandidates.rename_subst, TermCandidates.subst_rename]
    congr 1
    funext i
    cases i <;> rfl
  rw [← eq, VariableSpine.redexes_rename]

private theorem calls_occurs (i : Nat) (t : Term) (h : calls i t = true) :
    0 < occurrences i t := by
  induction t generalizing i with
  | var j => simp [calls] at h
  | lam t ih =>
    apply ih (i := i+1)
    simpa [calls] using h
  | app f u ihf ihu =>
    simp only [calls, Bool.or_eq_true, decide_eq_true_eq] at h
    unfold occurrences
    rcases h with h | h
    · rcases h with h | h
      · subst f
        simp [occurrences]
        omega
      · have hf := ihf (i := i) h
        omega
    · have hu := ihu (i := i) h
      omega

private theorem q_ne_rename (q : Term) (h : q ≠ .var 0) :
    rename (upRen Nat.succ) q ≠ .var 0 := by
  intro eq
  cases q with
  | var j =>
    cases j with
    | zero => exact h rfl
    | succ j => simp [Subject.rename, upRen] at eq
  | lam c => cases eq
  | app f a => cases eq

private theorem q_lam_rename (q a : Term)
    (h : ∀ d, q = .lam d → Returns (.lam a)) :
    ∀ d, rename (upRen Nat.succ) q = .lam d → Returns (.lam a) := by
  intro d eq
  cases q with
  | var j => simp [Subject.rename, upRen] at eq
  | app f u => simp [Subject.rename] at eq
  | lam c => exact h _ rfl

private theorem other_lift
    (s : Nat → Term) (i : Nat)
    (other : ∀ j, j ≠ i → ∃ k, s j = .var k) :
    ∀ j, j ≠ i+1 → ∃ k, lift s j = .var k := by
  intro j hj
  cases j with
  | zero => exact ⟨0, rfl⟩
  | succ j =>
    by_cases eq : j = i
    · exact (hj (by simp [eq])).elim
    · obtain ⟨k,hk⟩ := other j eq
      refine ⟨k+1,?_⟩
      simp [lift, Subject.rename, hk]

private theorem normal_app
    {f u : Term} (nf : redexes (.app f u) = 0) :
    redexes f = 0 ∧ redexes u = 0 ∧ ∀ c, f ≠ .lam c := by
  unfold redexes at nf
  refine ⟨by omega,by omega,?_⟩
  intro c eq
  subst f
  change 1 + redexes (.lam c) + redexes u = 0 at nf
  omega

private theorem make_app
    {f u : Term} (ne : Neutral f) (fn : redexes f = 0) (an : redexes u = 0) :
    redexes (.app f u) = 0 := by
  unfold redexes
  rw [fn, an]
  cases f with
  | var | app => rfl
  | lam c => exact (ne c rfl).elim

private theorem inst_neutral (v q u : Term) (q_ne : q ≠ .var 0)
    (q_lam : ∀ d, q = .lam d → Returns v) (noRet : ¬ Returns v) :
    Neutral (inst q u) := by
  cases q with
  | var j =>
    cases j with
    | zero => exact (q_ne rfl).elim
    | succ j => simp [inst, subst, one, Neutral]
  | app f a => simp [inst, subst, Neutral]
  | lam c => exact (noRet (q_lam _ rfl)).elim

private theorem argument_neutral (v : Term) (i : Nat) (u wu : Term)
    (huneut : ¬ Exception v i u → Neutral wu)
    (restrictions : (∀ c, u ≠ .lam c) ∧ u ≠ .var i ∧
      (Returns v → ¬ Once i u)) :
    Neutral wu := by
  apply huneut
  intro ex
  cases u with
  | var j =>
    simp [Exception] at ex
    exact restrictions.2.1 (congrArg Term.var ex)
  | lam c => exact restrictions.1 c rfl
  | app f a =>
    simp [Exception] at ex
    rcases ex with ⟨rfl,ret⟩
    exact (restrictions.2.2 ret ⟨_,rfl⟩).elim

private theorem develop_subst
    (a b q : Term) (i : Nat) (s : Nat → Term)
    (si : s i = .lam q) (q_nf : redexes q = 0)
    (live : 0 < occurrences 0 q)
    (q_ne : q ≠ .var 0)
    (q_lam : ∀ d, q = .lam d → Returns (.lam a))
    (q_calls : calls 0 q = true → Active (.lam q))
    (q_active : Active (.lam q) → Active (.lam a))
    (other : ∀ j, j ≠ i → ∃ k, s j = .var k)
    (bnf : redexes b = 0) (lim : Limits (.lam a) i b) :
    ∃ w, Develop (subst s b) w ∧ redexes w = 0 ∧
      (¬ Exception (.lam a) i b → Neutral w) := by
  induction b generalizing i s q with
  | var j =>
    by_cases eq : j = i
    · subst j
      refine ⟨.lam q,?_,by simpa [redexes] using q_nf,?_⟩
      · simpa [subst,si] using (.lam (.refl q))
      intro no
      exact (no (by simp [Exception])).elim
    · obtain ⟨k,hk⟩ := other j eq
      refine ⟨.var k,?_,rfl,?_⟩
      · simpa [subst,hk] using (.var k)
      · intro _
        simp [Neutral]
  | lam b ih =>
    have bnf' : redexes b = 0 := by simpa [redexes] using bnf
    have si' : lift s (i+1) = .lam (rename (upRen Nat.succ) q) := by
      simp [lift, si, Subject.rename]
    have q_nf' : redexes (rename (upRen Nat.succ) q) = 0 := by
      simpa [VariableSpine.redexes_rename] using q_nf
    have q_ne' : rename (upRen Nat.succ) q ≠ .var 0 :=
      q_ne_rename q q_ne
    have live' : 0 < occurrences 0 (rename (upRen Nat.succ) q) := by
      simpa [RelevantSupport.occurrences_upRen] using live
    have q_lam' : ∀ d, rename (upRen Nat.succ) q = .lam d →
        Returns (.lam a) := q_lam_rename q a q_lam
    have q_calls' : calls 0 (rename (upRen Nat.succ) q) = true →
        Active (.lam (rename (upRen Nat.succ) q)) := by
      intro h
      exact (BatchVisible.active_test q_nf').mpr h
    have q_active' : Active (.lam (rename (upRen Nat.succ) q)) →
        Active (.lam a) := by
      intro h
      exact q_active ((active_shift q).mp h)
    obtain ⟨w,step,nw,neut⟩ := ih (i := i+1) (s := lift s)
      (q := rename (upRen Nat.succ) q) si' q_nf' live' q_ne' q_lam' q_calls'
      q_active' (other_lift s i other) bnf' lim
    refine ⟨.lam w,.lam step,by simpa [redexes] using nw,?_⟩
    intro no
    exact (no (by simp [Exception])).elim
  | app f u ihf ihu =>
    obtain ⟨fnf,unf,fnot⟩ := normal_app bnf
    obtain ⟨wf,df,nwf,hfneut⟩ := ihf (i := i) (s := s) (q := q)
      si q_nf live q_ne q_lam q_calls q_active other fnf lim.1
    obtain ⟨wu,du,nwu,huneut⟩ := ihu (i := i) (s := s) (q := q)
      si q_nf live q_ne q_lam q_calls q_active other unf lim.2.1
    by_cases eq : f = .var i
    · subst f
      have direct := lim.2.2.2 rfl
      have safe : calls 0 q = true → Neutral wu := by
        intro hq
        have av := q_active (q_calls hq)
        have restrictions := direct av
        exact argument_neutral (.lam a) i u wu huneut restrictions
      obtain ⟨_,nres⟩ := NestDepth.extend q_nf du nwu safe
      have beta : Develop (subst s (.app (.var i) u)) (inst q wu) := by
        simpa [subst,si] using (.beta (.refl q) du live)
      refine ⟨inst q wu,beta,nres,?_⟩
      · intro no
        have noRet : ¬ Returns (.lam a) := by
          intro ret
          apply no
          simp [Exception,ret]
        exact inst_neutral (.lam a) q wu q_ne q_lam noRet
    · have f_ne_exception : ¬ Exception (.lam a) i f := by
        cases f with
        | var j =>
          intro ex
          simp [Exception] at ex
          exact eq (congrArg Term.var ex)
        | lam c =>
          intro _
          exact (fnot c rfl).elim
        | app g h =>
          intro ex
          simp [Exception] at ex
          rcases ex with ⟨rfl,ret⟩
          exact (lim.2.2.1 ret ⟨_,rfl⟩).elim
      refine ⟨.app wf wu,.app df du,make_app (hfneut f_ne_exception) nwf nwu,?_⟩
      intro _ c h
      cases h

theorem sufficient (nf : redexes b = 0) (nv : redexes a = 0)
    (use : 0 < occurrences 0 a) (ni : a ≠ .var 0)
    (lim : Limits (.lam a) 0 b) : BatchSpec.Ready b (.lam a) := by
  refine ⟨by simpa [redexes] using nv,?_⟩
  have q_calls : calls 0 a = true → Active (.lam a) :=
    (BatchVisible.active_test nv).mpr
  have q_active : Active (.lam a) → Active (.lam a) := id
  have other : ∀ j, j ≠ 0 → ∃ k, (one (.lam a)) j = .var k := by
    intro j hj
    cases j with
    | zero => exact (hj rfl).elim
    | succ j => exact ⟨j,rfl⟩
  obtain ⟨w,step,nw,_⟩ := develop_subst a b a 0 (one (.lam a))
    rfl nv use ni (by intro d h; cases h; trivial) q_calls q_active other nf lim
  exact ⟨w,step,nw⟩

private abbrev badBody := Term.app (Term.app (.var 0) Term.identity) (.var 1)
private abbrev idBody := Term.var 0
private abbrev constantBody := Term.var 1
private abbrev oneCallBody := Term.app (.var 0) (.var 1)

-- The omitted `a ≠ var 0` hypothesis is real.  The restrictions hold for
-- `(x I) z` and the identity input, but the double redex cannot finish in
-- one non-erasing parallel development.
example : redexes badBody = 0 := by decide
example : redexes idBody = 0 ∧ 0 < occurrences 0 idBody := by decide
example : Limits (.lam idBody) 0 badBody := by
  simp [Limits, Active, Returns, Once, idBody, Term.identity, inst, subst, one, redexes]
example : ¬ BatchSpec.Ready badBody (.lam idBody) := by
  intro h
  obtain ⟨w,step,nw⟩ := h.2
  have accepted : normalDevelopment (inst badBody (.lam idBody)) = some w :=
    normalDevelopment_complete step nw
  have rejected : normalDevelopment (inst badBody (.lam idBody)) = none := by
    decide
  rw [accepted] at rejected
  contradiction

-- The use condition is also needed because the call restrictions hold for
-- `x z` and the constant function λt.z, but non-erasing reduction cannot
-- contract that erasing call.
example : redexes oneCallBody = 0 ∧ redexes constantBody = 0 := by decide
example : ¬ 0 < occurrences 0 constantBody := by
  simp [occurrences]
example : Limits (.lam constantBody) 0 oneCallBody := by
  simp [Limits, Active, Returns, Once, constantBody]
example : ¬ BatchSpec.Ready oneCallBody (.lam constantBody) := by
  intro h
  obtain ⟨w,step,nw⟩ := h.2
  have accepted : normalDevelopment (inst oneCallBody (.lam constantBody)) = some w :=
    normalDevelopment_complete step nw
  have rejected : normalDevelopment (inst oneCallBody (.lam constantBody)) = none := by
    decide
  rw [accepted] at rejected
  contradiction

#print axioms sufficient

end NestSufficient
