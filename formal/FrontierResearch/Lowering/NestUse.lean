import FrontierResearch.Lowering.NestSpec

namespace FrontierResearch.Lowering.NestUse
open Problem5 Problem5.Omega Subject SingleRedex FixedOperator
open CriticalDemands (context)
open FreeHeadLowering (bottom)
open NormalHead (Develop)
open BatchSpec (Active Returns Once Limits unary fixed flexible mixed)
open Batch (Offers)
open UniformArrowOperand (calls)
open CriticalPositiveCall (declaration)
open NestSpec

def Separate (x y : Nat) : Term → Prop
  | .var _ => True
  | .lam c => Separate (x+1) (y+1) c
  | .app f a => Separate x y f ∧ Separate x y a ∧ (f = .var x → a ≠ .var y)

private theorem develop_app_cases {f a d : Term} (dev : Develop (.app f a) d) :
    (∃ F A, Develop f F ∧ Develop a A ∧ d = .app F A) ∨
      (∃ b B A, f = .lam b ∧ Develop b B ∧ Develop a A ∧ d = inst B A ∧
        0 < occurrences 0 B) := by
  cases dev with
  | app df da => exact .inl ⟨_,_,df,da,rfl⟩
  | beta db da used => exact .inr ⟨_,_,_,rfl,db,da,rfl,used⟩

private theorem active_rename_succ (v : Term) :
    Active (rename Nat.succ v) ↔ Active v := by
  cases v with
  | var => rfl
  | app => rfl
  | lam c =>
    change redexes (inst (rename (upRen Nat.succ) c) Term.identity) ≠ 0 ↔
      redexes (inst c Term.identity) ≠ 0
    have eq : rename Nat.succ (inst c Term.identity) =
        inst (rename (upRen Nat.succ) c) Term.identity := by
      simp only [inst, TermCandidates.rename_subst, TermCandidates.subst_rename]
      congr 1
      funext i
      cases i <;> rfl
    rw [← eq, VariableSpine.redexes_rename]

open RoundPairTyping

/-- Track one variable j that cannot be called in the normal endpoint.
It cannot have been called in c either. An active image of i cannot
even have received j as a direct argument. -/
private theorem trace (c : Term) (sj : s j = .var j) (ni : redexes (s i) = 0)
    (ej : e j ≠ bottom) (nf : redexes c = 0)
    (dev : Develop (subst s c) w) (good : Good e w) :
    calls j c = false ∧ (Active (s i) → Separate i j c) := by
  induction c generalizing i j s e w with
  | var => exact ⟨rfl, fun _ => trivial⟩
  | lam c ih =>
    cases dev with
    | lam step =>
      obtain ⟨pass,apart⟩ := ih (i := i+1) (j := j+1) (s := lift s)
        (by simp [lift,sj,Subject.rename])
        (by simp [lift,VariableSpine.redexes_rename,ni]) ej nf step (good_lam good)
      refine ⟨pass,fun hit => apart ?_⟩
      exact (active_rename_succ _).mpr hit
  | app f a l r =>
    unfold redexes at nf
    have fn : redexes f = 0 := by omega
    have arg : redexes a = 0 := by omega
    rcases develop_app_cases (f := subst s f) (a := subst s a) dev with
      ⟨F,A,lf,ra,rfl⟩ | ⟨b,B,A,src,db,ra,rfl,used⟩
    · obtain ⟨gf,ga,head⟩ := good_app good
      obtain ⟨pf,sf⟩ := l sj ni ej fn lf gf
      obtain ⟨pa,sa⟩ := r sj ni ej arg ra ga
      have ne : f ≠ .var j := by
        rintro rfl
        have d : Develop (.var j) F := by simpa [subst,sj] using lf
        cases d
        exact ej head
      refine ⟨by simp [calls,ne,pf,pa],fun hit => ⟨sf hit,sa hit,?_⟩⟩
      rintro rfl
      have d : Develop (s i) F := lf
      cases eq : s i with
      | app | var => rw [eq] at hit; contradiction
      | lam t =>
        rw [eq] at d
        cases d
        contradiction
    · -- A contraction is possible only at a variable supplied by s.
      -- The developed argument survives, even if copied several times.
      obtain ⟨gb,ga,head⟩ := RoundPairSupport.good_beta good used
      obtain ⟨pa,sa⟩ := r sj ni ej arg ra ga
      cases f with
      | lam t =>
        change 1 + redexes (.lam t) + redexes a = 0 at nf
        omega
      | app => contradiction
      | var k =>
        change s k = .lam b at src
        have ne : k ≠ j := by rintro rfl; rw [sj] at src; contradiction
        refine ⟨by simp [calls,ne,pa],fun hit => ⟨trivial,sa hit,?_⟩⟩
        intro eq same
        cases Term.var.inj eq
        subst a
        have d : Develop (.var j) A := by simpa [subst,sj] using ra
        cases d
        rw [src] at ni hit
        have eqB : b = B := Option.some.inj
          ((NormalHead.normalDevelopment_complete (.refl b) ni).symm.trans
            (NormalHead.normalDevelopment_complete db gb.1))
        subst B
        exact ej (head ((BatchVisible.active_test (b := b) ni).mp hit))

private theorem both (nf : redexes (.lam c) = 0) (h : Pair (.lam c) v u)
    (pa : ¬ Active u) : calls 0 c = false ∧ (Active v → Separate 1 0 c) := by
  cases h.inner with
  | @lam _ d step =>
    have nd : redexes d = 0 := h.outer.1
    have no : calls 0 d = false := Bool.eq_false_iff.mpr
      (fun hit => pa ((BatchVisible.active_test nd).mpr hit))
    have ok : Good (fun _ => bottom) (.lam d) := ⟨nd,by simp⟩
    obtain ⟨pass,apart⟩ := trace (s := lift (one v)) (i := 1) (j := 0) c rfl
      (by simp [lift,one,VariableSpine.redexes_rename,h.normal])
      (by simp [fresh,extendTypes,bottom]) nf step (RoundPairScope.fresh_good ok no)
    exact ⟨pass,fun hit => apart ((active_rename_succ _).mpr hit)⟩

theorem passive (nf : redexes (.lam c) = 0) (h : Pair (.lam c) v u)
    (pa : ¬ Active u) : calls 0 c = false := (both nf h pa).1

theorem separate (nf : redexes (.lam c) = 0) (h : Pair (.lam c) v u)
    (pa : ¬ Active u) (ac : Active v) : Separate 1 0 c := (both nf h pa).2 ac

end FrontierResearch.Lowering.NestUse
