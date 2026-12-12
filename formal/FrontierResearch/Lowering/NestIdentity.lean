import FrontierResearch.Lowering.NestSpec

namespace FrontierResearch.Lowering.NestIdentity
open Problem5 Problem5.Omega Subject SingleRedex FixedOperator
open CriticalDemands (context)
open FreeHeadLowering (bottom)
open NormalHead (Develop)
open BatchSpec (Active Returns Once Limits unary fixed flexible mixed)
open Batch (Offers)
open UniformArrowOperand (calls)
open CriticalPositiveCall (declaration)
open NestSpec

open RoundPairTyping RoundPairScope

abbrev ident := Ty.all .star (.arr (.var 0) (.var 0))
abbrev poly := Ty.all .star (.arr (.var 0) bottom)

private theorem kb : F1.HasKind d bottom .star := .all (.var rfl)

private theorem id_env (width : freeWidth (.lam (.lam c)) ≤ n) :
    Env [] (ident :: context n) (fun _ => bottom) (one Term.identity) (.lam c) := by
  intro i use
  have bound : i < freeWidth (.lam c) :=
    Nat.lt_of_not_ge (fun far => (Nat.ne_of_gt use) (OneUnusedSplice.no_far_use _ i far))
  cases i with
  | zero =>
    refine ⟨ident,Term.identity,rfl,.all (.arr (.var rfl) (.var rfl)),.refl _,rfl,trivial,?_⟩
    intro a b e f
    change Term.lam (.var 0) = .lam a at e
    cases e
    cases f
    exact ⟨.var 0,rfl,rfl⟩
  | succ i =>
    have lt : i < n := by simp only [freeWidth] at *; omega
    exact ⟨bottom,.var i,by simp [context,lt],kb,.refl _,rfl,rfl,by simp [one]⟩

/-- With I among the first inputs, its passive, non-returning image
allows the whole operator to preserve the identity type. -/
theorem operator (h : Pair (.lam c) Term.identity u) (nr : ¬ Returns u)
    (pa : ¬ Active u) (width : freeWidth (.lam (.lam c)) ≤ n) :
    F1.HasType [] (context n) (.lam (.lam c)) (.arr ident ident) := by
  cases h.inner with
  | @lam _ d inner =>
    have nf : redexes d = 0 := h.outer.1
    have no : calls 0 d = false := Bool.eq_false_iff.mpr
      (fun hit => pa ((BatchVisible.active_test nf).mpr hit))
    have ok : Good (fun _ => bottom) (.lam d) := ⟨nf,by simp⟩
    obtain ⟨_,typed,res⟩ := RoundPair.replay (under_fresh (id_env width)) inner (fresh_good ok no)
    refine .lam (.all (.arr (.var rfl) (.var rfl))) (.gen (.lam (.var rfl) ?_))
    exact RoundPair.as_argument typed res.1 (by rintro a rfl; exact nr trivial)

theorem offer_id (off : Offers n m v) (nr : ¬ Returns v) (pa : ¬ Active v) :
    F1.HasType [] (context n) m ident := by
  apply off.identity nr
  cases v with
  | var | app => simp [declaration,bottom]
  | lam b =>
    have ok : redexes (inst b Term.identity) = 0 := Decidable.byContradiction pa
    simp [declaration,ok]

theorem offer_poly (off : Offers n m v) (nr : ¬ Returns v) (pa : ¬ Active v)
    (ne : v ≠ Term.identity) : F1.HasType [] (context n) m poly := by
  have h := off.plain nr
  cases v with
  | var | app => exact .inst h (.all (.arr (.var rfl) kb))
  | lam b =>
    have ok : redexes (inst b Term.identity) = 0 := Decidable.byContradiction pa
    rw [declaration,if_pos ok] at h
    cases b with
    | lam => exact (nr trivial).elim
    | app => exact h
    | var j =>
      cases j with
      | zero => exact (ne rfl).elim
      | succ => exact h

end FrontierResearch.Lowering.NestIdentity
