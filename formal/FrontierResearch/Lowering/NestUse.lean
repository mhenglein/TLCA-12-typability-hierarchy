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

private theorem redexes_app_var (i : Nat) (a : Term) :
    redexes (.app (.var i) a) = redexes a := by
  simp [redexes]
  rfl

private theorem redexes_app_app (f a q : Term) :
    redexes (.app (.app f a) q) = redexes (.app f a) + redexes q := by
  simp [redexes]
  rfl

private theorem calls_absent
    (c d : Term) (i : Nat) (s : Nat → Term) (si : s i = .var i)
    (e : Nat → Ty) (ei : e i ≠ bottom) (cnf : redexes c = 0)
    (dev : Develop (subst s c) d) (good : RoundPairTyping.Good e d) :
    calls i c = false := by
  induction c generalizing s d i e with
  | var => simp [calls]
  | lam c ih =>
    have cnf' : redexes c = 0 := by simpa [redexes] using cnf
    cases dev with
    | lam dc =>
      have ei' : RoundPairTyping.extendTypes bottom e (i+1) ≠ bottom := by
        simpa [RoundPairTyping.extendTypes] using ei
      have si' : lift s (i+1) = .var (i+1) := by
        simp [lift, si, Subject.rename]
      have hd := ih (s := lift s) (d := _) (i := i+1)
        (e := RoundPairTyping.extendTypes bottom e) si' ei' cnf' dc
        (RoundPairTyping.good_lam good)
      simpa [calls] using hd
  | app f a ihf iha =>
    obtain ⟨F,A,df,da,rfl⟩ | ⟨b,B,A,source,db,da,rfl,used⟩ :=
      develop_app_cases (f := subst s f) (a := subst s a) dev
    · obtain ⟨gf,ga,right⟩ := RoundPairTyping.good_app good
      have fnf : redexes f = 0 := by
        cases f with
        | var j => rfl
        | app g q =>
          rw [redexes_app_app] at cnf
          omega
        | lam q =>
          change 1 + redexes (.lam q) + redexes a = 0 at cnf
          omega
      have anf : redexes a = 0 := by
        cases f with
        | var j => rw [redexes_app_var] at cnf; exact cnf
        | app g q =>
          rw [redexes_app_app] at cnf
          omega
        | lam q =>
          change 1 + redexes (.lam q) + redexes a = 0 at cnf
          omega
      have hf := ihf (s := s) (d := F) (i := i) (e := e) si ei fnf df gf
      have ha := iha (s := s) (d := A) (i := i) (e := e) si ei anf da ga
      simp only [calls, Bool.or_eq_true, decide_eq_true_eq] at hf ha ⊢
      have fnot : f ≠ .var i := by
        intro eq
        have df' : Develop (.var i) F := by
          simpa [eq, subst, si] using df
        cases df' with
        | var => exact ei (by simpa [RoundPairTyping.Head] using right)
      simp [fnot, hf, ha]
    · obtain ⟨_,ga,_⟩ := RoundPairSupport.good_beta good used
      have hf : calls i f = false := by
        cases f with
        | var j => simp [calls]
        | app g q =>
          exfalso
          have source' : .app (subst s g) (subst s q) = Term.lam b := by
            simpa [subst] using source
          cases source'
        | lam q =>
          change 1 + redexes (.lam q) + redexes a = 0 at cnf
          omega
      have anf : redexes a = 0 := by
        cases f with
        | var j => rw [redexes_app_var] at cnf; exact cnf
        | app g q =>
          rw [redexes_app_app] at cnf
          omega
        | lam q =>
          change 1 + redexes (.lam q) + redexes a = 0 at cnf
          omega
      have ha := iha (s := s) (d := A) (i := i) (e := e) si ei anf da ga
      simp only [calls, Bool.or_eq_true, decide_eq_true_eq] at hf ha ⊢
      have fnot : f ≠ .var i := by
        intro eq
        subst f
        have source' : s i = .lam b := by simpa [subst] using source
        rw [si] at source'
        cases source'
      simp [hf, ha, fnot]

private theorem calls_preserved
    (c d : Term) (i : Nat) (cnf : redexes c = 0)
    (dev : Develop c d) (dnf : redexes d = 0)
    (hit : calls i c = true) : calls i d = true := by
  apply Decidable.byContradiction
  intro no
  let e : Nat → Ty := fun j => if j = i then .var 0 else bottom
  have good : RoundPairTyping.Good e d := by
    refine ⟨dnf, ?_⟩
    intro j hj
    by_cases eq : j = i
    · exact (no (eq ▸ hj)).elim
    · simp [e, eq]
  have ei : e i ≠ bottom := by simp [e, bottom]
  have eqc : subst (fun k => .var k) c = c :=
    (VariableSpine.subst_vars c id).trans (rename_id c)
  have dev' := dev
  rw [← eqc] at dev'
  have absent := calls_absent c d i (fun k => .var k) rfl e ei cnf dev' good
  exact no (by simpa [absent] using hit)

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

private theorem separate_subst
    (c d : Term) (i j : Nat) (s : Nat → Term) (e : Nat → Ty) (q : Term)
    (si : s i = .lam q) (sj : s j = .var j)
    (active : Active (.lam q))
    (q_nf : redexes q = 0)
    (nonlam : ∀ k, k ≠ i → ∀ b, s k ≠ .lam b)
    (ej : e j ≠ bottom) (cnf : redexes c = 0)
    (dev : Develop (subst s c) d) (good : RoundPairTyping.Good e d) :
    Separate i j c := by
  induction c generalizing s d i j e q with
  | var => simp [Separate]
  | lam c ih =>
    have cnf' : redexes c = 0 := by simpa [redexes] using cnf
    cases dev with
    | lam dc =>
      have si' : lift s (i+1) = .lam (rename (upRen Nat.succ) q) := by
        simp [lift, si, Subject.rename, upRen]
      have sj' : lift s (j+1) = .var (j+1) := by
        simp [lift, sj, Subject.rename]
      have nonlam' : ∀ k, k ≠ i+1 → ∀ b, lift s k ≠ .lam b := by
        intro k hk b hb
        cases k with
        | zero => simp [lift] at hb
        | succ k =>
          by_cases eq : k = i
          · subst k; exact (hk rfl).elim
          · have old := nonlam k eq
            simp [lift] at hb
            cases hs : s k with
            | var t => simp [hs, Subject.rename] at hb
            | app f a => simp [hs, Subject.rename] at hb
            | lam z => exact (old z hs).elim
      have ej' : RoundPairTyping.extendTypes bottom e (j+1) ≠ bottom := by
        simpa [RoundPairTyping.extendTypes] using ej
      have active' : Active (.lam (rename (upRen Nat.succ) q)) := by
        simpa [Subject.rename] using (active_rename_succ (.lam q)).mpr active
      have q_nf' : redexes (rename (upRen Nat.succ) q) = 0 := by
        simpa [VariableSpine.redexes_rename] using q_nf
      have hd := ih (s := lift s) (d := _) (i := i+1) (j := j+1)
        (e := RoundPairTyping.extendTypes bottom e)
        (q := rename (upRen Nat.succ) q)
        si' sj' active' q_nf' nonlam' ej' cnf' dc (RoundPairTyping.good_lam good)
      exact hd
  | app f a ihf iha =>
    have fnf : redexes f = 0 := by
      cases f with
      | var t => rfl
      | app g t => rw [redexes_app_app] at cnf; omega
      | lam t => change 1 + redexes (.lam t) + redexes a = 0 at cnf; omega
    have anf : redexes a = 0 := by
      cases f with
      | var t => rw [redexes_app_var] at cnf; exact cnf
      | app g t => rw [redexes_app_app] at cnf; omega
      | lam t => change 1 + redexes (.lam t) + redexes a = 0 at cnf; omega
    obtain ⟨F,A,df,da,rfl⟩ | ⟨b,B,A,source,db,da,rfl,used⟩ :=
      develop_app_cases (f := subst s f) (a := subst s a) dev
    · obtain ⟨gf,ga,right⟩ := RoundPairTyping.good_app good
      have hf := ihf (s := s) (d := F) (i := i) (j := j) (e := e) (q := q)
        si sj active q_nf nonlam ej fnf df gf
      have ha := iha (s := s) (d := A) (i := i) (j := j) (e := e) (q := q)
        si sj active q_nf nonlam ej anf da ga
      refine ⟨hf,ha,?_⟩
      intro eqf _
      have df' : Develop (.lam q) F := by simpa [eqf, si, subst] using df
      cases df' with
      | lam dQ => simpa [RoundPairTyping.Head] using right
    · obtain ⟨goodB,ga,head⟩ := RoundPairSupport.good_beta good used
      have hf : f = .var i := by
        cases f with
        | var t =>
          have source' : s t = .lam b := by simpa [subst] using source
          by_cases eq : t = i
          · exact congrArg Term.var eq
          · exact (nonlam t eq b source').elim
        | app g t =>
          have source' : .app (subst s g) (subst s t) = Term.lam b := by
            simpa [subst] using source
          cases source'
        | lam t =>
          change 1 + redexes (.lam t) + redexes a = 0 at cnf
          omega
      have ha : Separate i j a := by
        exact iha (s := s) (d := A) (i := i) (j := j) (e := e) (q := q)
          si sj active q_nf nonlam ej anf da ga
      have hsf : Separate i j f := by
        rw [hf]
        simp [Separate]
      refine ⟨hsf,ha,?_⟩
      · intro _ eq
        rw [eq] at da
        have da' : Develop (subst s (.var j)) A := da
        simp only [subst] at da'
        rw [sj] at da'
        cases da' with
        | var =>
          have source' : s i = Term.lam b := by simpa [hf, subst] using source
          have bq : b = q := Term.lam.inj (source'.symm.trans si)
          have active_b : Active (.lam b) := by simpa [bq] using active
          have calls_b : calls 0 b = true := by
            apply (BatchVisible.active_test (b := b) (by simpa [bq] using q_nf)).mp
            exact active_b
          have calls_B : calls 0 B = true :=
            calls_preserved b B 0 (by simpa [bq] using q_nf) db goodB.1 calls_b
          exact (ej (by simpa [RoundPairTyping.Head] using head calls_B)).elim

theorem passive (nf : redexes (.lam c) = 0) (h : Pair (.lam c) v u)
    (pa : ¬ Active u) : calls 0 c = false := by
  have c_nf : redexes c = 0 := by simpa [redexes] using nf
  cases h.inner with
  | @lam _ d hd =>
    have d_nf : redexes d = 0 := by simpa [redexes] using h.outer.1
    let e : Nat → Ty := fun j => if j = 0 then .var 0 else bottom
    have ed : RoundPairTyping.Good e d := by
      refine ⟨d_nf, ?_⟩
      intro j hj
      by_cases eq : j = 0
      · subst j
        exact (pa ((BatchVisible.active_test d_nf).mpr hj)).elim
      · simp [e, eq]
    have ei : e 0 ≠ bottom := by
      simp [e, bottom]
    exact calls_absent c d 0 (lift (one v)) (by simp [lift]) e ei c_nf hd ed

theorem separate (nf : redexes (.lam c) = 0) (h : Pair (.lam c) v u)
    (pa : ¬ Active u) (ac : Active v) : Separate 1 0 c := by
  have c_nf : redexes c = 0 := by simpa [redexes] using nf
  cases h.inner with
  | @lam _ d hd =>
    have d_nf : redexes d = 0 := by simpa [redexes] using h.outer.1
    let e : Nat → Ty := fun k => if k = 0 then .var 0 else bottom
    have ed : RoundPairTyping.Good e d := by
      refine ⟨d_nf, ?_⟩
      intro k hk
      by_cases eq : k = 0
      · subst k
        exact (pa ((BatchVisible.active_test d_nf).mpr hk)).elim
      · simp [e, eq]
    have e0 : e 0 ≠ bottom := by simp [e, bottom]
    obtain ⟨q, rfl⟩ : ∃ q, v = .lam q := by
      cases v with
      | var t => simp [Active] at ac
      | app f a => simp [Active] at ac
      | lam q => exact ⟨q, rfl⟩
    let q' := rename (upRen Nat.succ) q
    have si : lift (one (.lam q)) 1 = .lam q' := by
      simp [q', lift, one, Subject.rename]
    have sj : lift (one (.lam q)) 0 = .var 0 := by simp [lift, one]
    have activeq : Active (.lam q') := by
      have activeq0 : Active (rename Nat.succ (.lam q)) :=
        (active_rename_succ (.lam q)).mpr ac
      change Active (.lam q') at activeq0
      exact activeq0
    have q_nf : redexes q' = 0 := by
      have q0 : redexes q = 0 := by
        simpa [redexes] using h.normal
      simpa [q', VariableSpine.redexes_rename] using q0
    have nonlam : ∀ k, k ≠ 1 → ∀ b, lift (one (.lam q)) k ≠ .lam b := by
      intro k hk b hb
      cases k with
      | zero => simp [lift, one] at hb
      | succ k =>
        by_cases eq : k = 0
        · subst k
          exact (hk rfl).elim
        · cases k with
          | zero => exact (eq rfl).elim
          | succ k => simpa [lift, one, Subject.rename] using hb
    exact separate_subst c d 1 0 (lift (one (.lam q))) e q'
      si sj activeq q_nf nonlam e0 c_nf hd ed

end FrontierResearch.Lowering.NestUse
