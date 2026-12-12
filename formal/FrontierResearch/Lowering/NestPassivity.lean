import FrontierResearch.Lowering.NestSufficient
namespace FrontierResearch.Lowering.NestPassivity
open Problem5 Problem5.Omega
open Subject SingleRedex FixedOperator NormalHead
open BatchSpec (Active)
open UniformArrowOperand (calls)
open NestDepth (Neutral)

open NestSufficient (quiet_rename)

private theorem shifted (no : calls j b = false) :
    calls (j+1) (rename Nat.succ b) = false := quiet_rename _ (fun _ h => Nat.succ.inj h) no

private theorem subst_safe (b : Term) (map : ∀ i, calls k (s i) = false)
    (safe : ∀ i, s i = .var k → calls i b = false) : calls k (subst s b) = false := by
  induction b generalizing s k with
  | var i => exact map i
  | lam b ih =>
    apply ih (s := lift s) (k := k+1)
    · rintro (_|i)
      · rfl
      · exact shifted (map i)
    · rintro (_|i) eq
      · simp [lift] at eq
      · change rename Nat.succ (s i) = .var (k+1) at eq
        apply safe i
        generalize e : s i = t at eq ⊢
        cases t with
        | var j => exact congrArg Term.var (Nat.succ.inj (Term.var.inj eq))
        | lam | app => contradiction
  | app f a l r =>
    simp only [calls,Bool.or_eq_false_iff,decide_eq_false_iff_not,subst] at safe ⊢
    refine ⟨⟨?_,l map (fun i h => (safe i h).1.2)⟩,r map (fun i h => (safe i h).2)⟩
    cases f with
    | lam | app => intro h; contradiction
    | var i => exact fun h => (safe i h).1.1 rfl

/-- The substitution does not call the protected variable j. Only j itself
can map to bare j. An inserted lambda is passive and cannot return its
parameter or j as a bare variable. -/
private def Env (j : Nat) (s : Nat → Term) :=
  ∀ i, redexes (s i) = 0 ∧ calls j (s i) = false ∧ (s i = .var j → i = j) ∧
    ∀ t, s i = .lam t → calls 0 t = false ∧ t ≠ .var 0 ∧ t ≠ .var (j+1)

private theorem under (e : Env j s) : Env (j+1) (lift s) := by
  rintro (_|i)
  · exact ⟨rfl,rfl,by simp [lift],by simp [lift]⟩
  obtain ⟨nf,no,bare,lam⟩ := e i
  refine ⟨by simp [lift,VariableSpine.redexes_rename,nf],shifted no,?_,?_⟩
  · intro eq
    apply congrArg Nat.succ
    apply bare
    change rename Nat.succ (s i) = .var (j+1) at eq
    generalize h : s i = x at eq ⊢
    cases x with
    | var k => exact congrArg Term.var (Nat.succ.inj (Term.var.inj eq))
    | lam | app => contradiction
  · intro t eq
    change rename Nat.succ (s i) = .lam t at eq
    cases h : s i with
    | var | app => rw [h] at eq;contradiction
    | lam b =>
      obtain ⟨p,ni,ne⟩ := lam b h
      rw [h] at eq
      obtain rfl := Term.lam.inj eq
      refine ⟨quiet_rename _ ?_ p,?_,?_⟩
      · rintro (_|k) h
        · rfl
        · contradiction
      · cases b with
        | var k => cases k with
          | zero => exact (ni rfl).elim
          | succ => simp [rename,upRen]
        | app | lam => intro h;contradiction
      · cases b with
        | var k => cases k with
          | zero => exact (ni rfl).elim
          | succ => simp [rename,upRen] at ne ⊢;exact ne
        | app | lam => intro h;contradiction

/-- If a function position becomes bare j, it was already j. This rules
out exposing a new call of j by contracting the left side of (x j) a. -/
private theorem pass (e : Env j s) (nf : redexes b = 0) (no : calls j b = false)
    (step : Develop (subst s b) w) : calls j w = false ∧ (w = .var j → b = .var j) := by
  induction b generalizing j s w with
  | var i =>
    have eq := NestDepth.still (e i).1 step
    rw [eq]
    exact ⟨(e i).2.1,fun h => congrArg Term.var ((e i).2.2.1 h)⟩
  | lam b ih =>
    cases step with
    | lam d => exact ⟨(ih (under e) nf no d).1,by simp⟩
  | app f a l r =>
    have ne : Neutral f := by
      rintro c rfl
      change 1 + _ + _ = 0 at nf
      omega
    unfold redexes at nf
    simp only [calls,Bool.or_eq_false_iff,decide_eq_false_iff_not] at no
    change Develop (.app (subst s f) (subst s a)) _ at step
    generalize he : subst s f = F at step
    cases step with
    | app df da =>
      subst F
      obtain ⟨nf',bare⟩ := l e (by omega) no.1.2 df
      have na' := (r e (by omega) no.2 da).1
      refine ⟨?_,by simp⟩
      simp only [calls,Bool.or_eq_false_iff,decide_eq_false_iff_not]
      exact ⟨⟨fun h => no.1.1 (bare h),nf'⟩,na'⟩
    | @beta c C _ A dc da used =>
      have pa := (r e (by omega) no.2 da).1
      cases f with
      | lam b => exact (ne b rfl).elim
      | app => contradiction
      | var i =>
        obtain ⟨ni,nc,_,ok⟩ := e i
        change s i = .lam c at he
        obtain ⟨quiet,id,other⟩ := ok c he
        rw [he] at ni nc
        have eq := NestDepth.still (t := c) ni dc
        subst C
        refine ⟨subst_safe c (s := one A) ?_ ?_,?_⟩
        · rintro (_|k)
          · exact pa
          · rfl
        · rintro (_|k) eq
          · exact quiet
          · have e : k = j := Term.var.inj eq
            subst k
            exact nc
        · intro eq
          cases c with
          | app | lam => contradiction
          | var k =>
            cases k with
            | zero => exact (id rfl).elim
            | succ k =>
              have e : k = j := Term.var.inj eq
              subst k
              exact (other rfl).elim

theorem previous (nf : redexes (.lam c) = 0) (pair : NestSpec.Pair (.lam c) v (.lam u))
    (ni : u ≠ .var 0) (step : Develop (inst (.lam c) (.lam u)) (.lam w))
    (nw : redexes w = 0) (hit : BatchSpec.Active (.lam w)) : BatchSpec.Active (.lam u) := by
  apply Classical.byContradiction
  intro no
  have quiet := NestUse.passive nf pair no
  have nu : redexes u = 0 := pair.outer.1
  have no0 : calls 0 u = false :=
    Bool.eq_false_iff.mpr (fun h => no ((BatchVisible.active_test nu).mpr h))
  have e : Env 0 (lift (one (.lam u))) := by
    rintro (_|k)
    · exact ⟨rfl,rfl,fun _ => rfl,by simp [lift]⟩
    cases k with
    | succ k => simp [lift,one,rename,redexes,calls]
    | zero =>
      have unused : calls 1 (rename (upRen Nat.succ) u) = false := by
        apply quiet_rename (upRen Nat.succ) _ no0
        rintro (_|i) h <;> simp [upRen] at h
      refine ⟨by simp [lift,one,VariableSpine.redexes_rename,redexes,nu],
        unused,by simp [lift,one,rename],?_⟩
      intro t ht
      change Term.lam (rename (upRen Nat.succ) u) = .lam t at ht
      obtain rfl := Term.lam.inj ht
      refine ⟨quiet_rename _ ?_ no0,?_,?_⟩
      · rintro (_|i) h
        · rfl
        · contradiction
      · cases u with
        | var i => cases i with
          | zero => exact (ni rfl).elim
          | succ => simp [rename,upRen]
        | lam | app => intro h;contradiction
      · cases u with
        | var i => cases i <;> simp [rename,upRen]
        | lam | app => intro h;contradiction
  cases step with
  | lam d =>
    have quietW := (pass (b := c) e nf quiet d).1
    rw [(BatchVisible.active_test nw).mp hit] at quietW
    contradiction
end FrontierResearch.Lowering.NestPassivity
