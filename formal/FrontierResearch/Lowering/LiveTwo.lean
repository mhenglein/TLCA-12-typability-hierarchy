import FrontierResearch.Lowering.LivePair

/-! A two-round operand suffices in the three-round self-call question. -/
namespace FrontierResearch.Lowering.LiveTwo
open Problem5 Problem5.Omega Subject SubjectPreservation SingleRedex FixedOperator NormalHead
open FreeHeadLowering (bottom)
open LiveRoles LiveRoles.Role LiveTypes
open BatchSpec (Active Returns Limits Once)
open CriticalDemands (context)
open Sweep (Path step)

private theorem kb : F1.HasKind d bottom .star := .all (.var rfl)
private theorem wf (n : Nat) : WellFormed d (context n) :=
  fun _ mem => (List.mem_replicate.mp mem).2 ▸ kb

private def marked (i : Nat) (j : Nat) : Role := if j = i then arrow else free

private theorem ordinary (ret : z = false → Returns v)
    (ne : ∀ c, m ≠ .lam c) (notVar : m ≠ .var i) (ok : Returns v → ¬ Once i m) :
    role z (marked i) m = free := by
  cases m with
  | lam b => exact (ne b rfl).elim
  | var j => exact if_neg (fun eq => notVar (congrArg Term.var eq))
  | app f a =>
    cases f with
    | app f b =>
      simp only [role]
      cases h : role z (marked i) f <;> cases z <;> rfl
    | lam => rfl
    | var j =>
      by_cases eq : j = i
      · subst j
        cases z
        · exact (ok (ret rfl) ⟨a,rfl⟩).elim
        · simp [role,marked,after]
      · simp [role,marked,eq,after]

private theorem check (act : Active v) (ret : z = false → Returns v)
    (nf : redexes m = 0) (lim : Limits v i m) : Good z (marked i) m := by
  induction m generalizing i with
  | var => trivial
  | lam c ih =>
    have eq : add free (marked i) = marked (i+1) := by
      funext j
      cases j <;> simp [add,marked]
    rw [Good,eq]
    exact ih nf lim
  | app f a l h =>
    unfold redexes at nf
    obtain ⟨lf,la,one,use⟩ := lim
    refine ⟨l (by omega) lf,h (by omega) la,?_⟩
    by_cases eq : f = .var i
    · obtain ⟨ne,no,nest⟩ := use eq act
      exact .inr ⟨by simp [role,eq,marked],ordinary ret ne no nest⟩
    · have ne : ∀ c, f ≠ .lam c := by
        rintro c rfl
        change 1 + redexes (.lam c) + redexes a = 0 at nf
        omega
      exact .inl (ordinary ret ne eq one)

private theorem plain (m : Term) (nf : redexes m = 0) : Good z (fun _ => free) m := by
  induction m with
  | var => trivial
  | lam b ih =>
    have eq : add free (fun _ => free) = fun _ => free := by funext i; cases i <;> rfl
    rw [Good,eq]; exact ih nf
  | app f a l h =>
    obtain ⟨ne,nl,nr⟩ := NestDepth.app_nf nf
    refine ⟨l nl,h nr,.inl ?_⟩
    cases f with
    | lam => exact (ne _ rfl).elim
    | var => rfl
    | app f b =>
      simp only [role]
      cases f with
      | var | lam => rfl
      | app f c =>
        simp only [role]
        cases h : role z (fun _ => free) f <;> cases z <;> rfl

private theorem ctx (n : Nat) : (context n).map (Ty.rename Nat.succ) = context n := by
  simp [context,bottom,Ty.rename,upRen]

private theorem at_lambda (first : Develop a (.lam c)) (next : Develop c b)
    (nf : redexes b = 0) (z : Bool)
    (can : Good z (add arrow (fun _ => free)) b) :
    ∃ p, F1.HasType [.star] (context (freeWidth a)) a p ∧
      ((∃ r, p = .all .star (.arr (.var 0) r)) ∨
        ∃ r, p = .all .star (.arr (mark z (.var 0)) r) ∧
          Result z (add arrow (fun _ => free)) (fresh (fun _ => bottom)) (.var 1) b r) := by
  have kx : F1.HasKind [.star] (.var 0) .star := .var rfl
  have ok := plain (z := z) (.lam b) nf
  obtain ⟨p,source,fit⟩ := LivePair.typing first (.lam next) ok kx (wf (freeWidth a))
    (t := fun _ => bottom) (by
      intro i use
      have bound : i < freeWidth a :=
        Nat.lt_of_not_ge fun far => (Nat.ne_of_gt use) (OneUnusedSplice.no_far_use a i far)
      simp [context,bound,slot])
  refine ⟨p,source,?_⟩
  rcases fit.2 c b rfl rfl with ⟨_,r,h,_⟩|⟨_,⟨_,h⟩|⟨no,_⟩⟩
  · exact .inl ⟨r,h⟩
  · exact .inr h
  · exact (no can).elim

private theorem either (first : Develop a (.lam c)) (next : Develop c b)
    (nf : redexes b = 0) (act : Active (.lam b)) (lim : Limits (.lam b) 0 b)
    (z : Bool) (ret : z = false ↔ Returns (.lam b)) :
    F1.Typable (.app Term.selfApp a) := by
  have eq : add arrow (fun _ => free) = marked 0 := by
    funext j; cases j <;> simp [add,marked]
  have ok := check act ret.mp nf lim
  rw [← eq] at ok
  obtain ⟨p,h,domain⟩ := at_lambda first next nf z ok
  have supplied : F1.HasType [] (context (freeWidth a)) a (.all .star p) :=
    .gen (by rw [ctx]; exact h)
  apply LiveSelf.close supplied
  rcases domain with ⟨r,rfl⟩ | ⟨r,rfl,res⟩
  · intro g f fn
    have use := F1.HasType.inst fn kb
    exact ⟨_,.app (.inst use (F1.Boundary.typing_is_proper fn)) fn⟩
  cases z with
  | false => exact LiveSelf.any_arrow r
  | true =>
    have out : r = bottom := by
      cases b with
      | lam c => exact (Bool.noConfusion (ret.mpr trivial))
      | var i => cases i <;> exact (act rfl).elim
      | app f u =>
        cases f <;> simp [Result,call,yieldTy] at res <;> exact res
    subst r
    intro g f fn
    have inner := F1.HasType.inst (.inst fn kb) kb
    have outer := F1.HasType.inst (.inst fn (.arr kb kb)) kb
    exact ⟨_,.app outer inner⟩

/-- A late lambda has only the last round for both copies. If it
calls its own input, substituting the other lambda leaves a redex. -/
private theorem late (d : Develop (.app (.lam b) (.lam b)) w)
    (nf : redexes w = 0) (nb : redexes b = 0) : ¬ Active (.lam b) := by
  intro act
  cases d with
  | app left _ => cases left; exact (NestDepth.app_nf nf).1 _ rfl
  | beta db da used =>
    obtain ⟨_,_,op⟩ := RoundPairSupport.good_beta (e := fun _ => bottom) ⟨nf,by simp⟩ used
    rw [NestDepth.still nb db,NestDepth.still (t := .lam b) nb da] at op
    exact op ((BatchVisible.active_test nb).mp act)

private theorem active (first : Develop a A) (next : Develop A (.lam b))
    (nf : redexes b = 0) (act : Active (.lam b)) (path : Path 2 (.app A A) w)
    (nw : redexes w = 0) (complete : step A = .lam b) :
    F1.Typable (.app Term.selfApp a) := by
  have tail : Path 1 (step (.app A A)) w := by
    obtain ⟨_,d,rest⟩ := path
    exact Sweep.strip rest nw (Sweep.triangle d)
  obtain ⟨_,last,rfl⟩ := tail
  cases A with
  | var | app =>
    rw [step,complete] at last
    · exact (late last nw nf act).elim
    · simp
  | lam c =>
    cases next with
    | lam db =>
      have use := SweepSafe.positive path nw (.beta (b := c) (v := .lam c))
      have hit := Nat.lt_of_lt_of_le use (Sweep.grows db 0)
      have eq : step c = b := Term.lam.inj complete
      rw [step,step,eq,if_pos hit] at last
      have lim := BatchShape.limits (b := b) nf (v := .lam b) ⟨nf,_,last,nw⟩
      by_cases ret : Returns (.lam b)
      · exact either first db nf act lim false (by simp [ret])
      · exact either first db nf act lim true (by simp [ret])

/-- The operand's own schedule need not be part of the given schedule
for Δ a. It can expose a lambda only at the end. -/
theorem two (path : Path 3 (.app Term.selfApp a) w) (nw : redexes w = 0)
    (finishes : SelfSteps.Two a) : F1.Typable (.app Term.selfApp a) := by
  have nf : redexes (step (step a)) = 0 := Sweep.two_iff.mpr finishes
  have start := Sweep.develops a
  have next := Sweep.develops (step a)
  by_cases act : Active (step (step a))
  · have test := LiveSelf.copies path nw
    generalize eq : step (step a) = v at next nf act
    cases v with
    | var | app => contradiction
    | lam b => exact active start next nf act test nw eq
  · exact LiveSelf.passive start next nf act

end FrontierResearch.Lowering.LiveTwo
