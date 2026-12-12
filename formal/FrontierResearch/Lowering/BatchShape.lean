import FrontierResearch.Lowering.BatchSpec

/-! A normal operator body imposes only the two syntactic restrictions
recorded by `Batch.Limits` on a normal input that completes its calls in one
positive parallel round. -/
namespace FrontierResearch.Lowering.Batch

open Problem5 Problem5.Omega Subject SingleRedex FixedOperator CriticalDemands
open FreeHeadLowering (bottom)
open NormalHead (Develop)
open CriticalPositiveCall (declaration)

private def image : Nat → Term → Term
  | 0, v => v
  | d+1, v => rename Nat.succ (image d v)

private def subAt : Nat → Term → Nat → Term
  | 0, v => one v
  | d+1, v => lift (subAt d v)

private theorem subAt_selected (d : Nat) (v : Term) :
    subAt d v d = image d v := by
  induction d with
  | zero => rfl
  | succ d ih =>
    simp only [subAt, lift]
    rw [ih]
    rfl

private theorem image_redexes (d : Nat) (v : Term) :
    redexes (image d v) = redexes v := by
  induction d with
  | zero => rfl
  | succ d ih =>
    simp only [image]
    rw [VariableSpine.redexes_rename, ih]

private theorem rename_inst (r : Nat → Nat) (b u : Term) :
    rename r (inst b u) = inst (rename (upRen r) b) (rename r u) := by
  simp only [inst, TermCandidates.rename_subst, TermCandidates.subst_rename]
  congr 1
  funext i
  cases i <;> rfl

private theorem rename_identity (r : Nat → Nat) :
    rename r Term.identity = Term.identity := by
  rfl

private theorem active_rename (r : Nat → Nat) (v : Term) :
    Active (rename r v) ↔ Active v := by
  cases v with
  | var | app => simp [Active, Subject.rename]
  | lam c =>
    change redexes (inst (rename (upRen r) c) Term.identity) ≠ 0 ↔
      redexes (inst c Term.identity) ≠ 0
    have eq := rename_inst r c Term.identity
    rw [rename_identity] at eq
    rw [← eq, VariableSpine.redexes_rename]

private theorem active_image (d : Nat) (h : Active v) :
    Active (image d v) := by
  induction d with
  | zero => exact h
  | succ d ih =>
    exact (active_rename Nat.succ _).mpr ih

private theorem app_normal (h : redexes (.app f a) = 0) :
    redexes f = 0 ∧ redexes a = 0 ∧ ∀ c, f ≠ .lam c := by
  change _ + redexes f + redexes a = 0 at h
  refine ⟨by omega,by omega,?_⟩
  rintro c rfl
  change 1 + redexes (.lam c) + redexes a = 0 at h
  omega

private theorem develop_lam_shape {c n : Term} (d : Develop (.lam c) n) :
    ∃ C, n = .lam C := by
  cases d with
  | @lam c C dc => exact ⟨C, rfl⟩

private theorem image_lam_shape (d : Nat) (c : Term) :
    ∃ C, image d (.lam c) = .lam C := by
  induction d with
  | zero => exact ⟨c, rfl⟩
  | succ d ih =>
    obtain ⟨C, hC⟩ := ih
    exact ⟨rename (upRen Nat.succ) C, by simp [image, hC, Subject.rename]⟩

private theorem returns_rename (r : Nat → Nat) (h : Returns v) :
    Returns (rename r v) := by
  cases v with
  | var => simp [Returns] at h
  | app f a => simp [Returns] at h
  | lam c =>
    cases c with
    | var => simp [Returns] at h
    | app f a => simp [Returns] at h
    | lam b => simp [Returns, Subject.rename]

private theorem returns_image (d : Nat) (h : Returns v) :
    Returns (image d v) := by
  induction d with
  | zero => exact h
  | succ d ih => exact returns_rename Nat.succ ih

private theorem returns_image_shape (d : Nat) (h : Returns v) :
    ∃ c, image d v = .lam (.lam c) := by
  have h' := returns_image d h
  generalize hz : image d v = z at h'
  cases z with
  | var => simp [Returns] at h'
  | app f a => simp [Returns] at h'
  | lam c =>
    cases c with
    | var => simp [Returns] at h'
    | app f a => simp [Returns] at h'
    | lam b => exact ⟨b, rfl⟩

private theorem returns_once_lambda (d : Nat) (h : Returns v)
    {q w : Term} (dev : Develop (.app (image d v) q) w)
    (normal : redexes w = 0) : ∃ c, w = .lam c := by
  obtain ⟨b, image_shape⟩ := returns_image_shape d h
  rw [image_shape] at dev
  cases dev with
  | @app _ F _ U df du =>
    obtain ⟨F_nf, U_nf, F_not_lam⟩ := app_normal normal
    obtain ⟨B, F_shape⟩ := develop_lam_shape df
    exact (F_not_lam B (by rw [F_shape])).elim
  | @beta _ C _ U dc du positive =>
    obtain ⟨B, C_shape⟩ := develop_lam_shape dc
    refine ⟨subst (lift (one U)) B, ?_⟩
    rw [C_shape]
    rfl

private theorem used_normal (b : Term) (s : Nat → Term)
    (normal : redexes (subst s b) = 0)
    (positive : 0 < occurrences i b) : redexes (s i) = 0 := by
  induction b generalizing s i with
  | var j =>
    by_cases eq : i = j
    · subst j
      exact normal
    · simp [occurrences,eq] at positive
  | lam b ih =>
    have low := ih (lift s) normal (i := i+1) positive
    simpa [lift,VariableSpine.redexes_rename] using low
  | app f a ihf iha =>
    obtain ⟨nf,na,_⟩ := app_normal normal
    change 0 < occurrences i f + occurrences i a at positive
    by_cases left : 0 < occurrences i f
    · exact ihf s nf left
    · exact iha s na (by omega)

private theorem develop_normal {m n : Term} (d : Develop m n) (normal : redexes m = 0) :
    m = n := by
  induction d with
  | var => rfl
  | @lam b B d ih =>
    have body : redexes b = 0 := by simpa [redexes] using normal
    rw [ih body]
  | app l r ihl ihr =>
    obtain ⟨nf,na,_⟩ := app_normal normal
    rw [ihl nf, ihr na]
  | @beta b B u U db du positive =>
    change 1 + redexes (.lam b) + redexes u = 0 at normal
    omega

private theorem develop_app_normal {f a w : Term} (d : Develop (.app f a) w)
    (normal : redexes w = 0) :
    (∃ F A, Develop f F ∧ Develop a A ∧ w = .app F A ∧
        redexes F = 0 ∧ redexes A = 0 ∧ ∀ c, F ≠ .lam c) ∨
      (∃ c C U, f = .lam c ∧ Develop c C ∧ Develop a U ∧
        0 < occurrences 0 C ∧ w = inst C U ∧ redexes U = 0) := by
  cases d with
  | @app f F a A df da =>
    obtain ⟨F_nf, A_nf, F_not_lam⟩ := app_normal normal
    exact Or.inl ⟨F, A, df, da, rfl, F_nf, A_nf, F_not_lam⟩
  | @beta c C u U dc du positive =>
    have U_nf : redexes U = 0 := by
      have h := used_normal C (one U) (by simpa [inst] using normal) positive
      simpa [one] using h
    exact Or.inr ⟨c, C, U, rfl, dc, du, positive, rfl, U_nf⟩

private theorem subAt_normal (d : Nat) (v : Term) (i : Nat)
    (v_nf : redexes v = 0) : redexes (subAt d v i) = 0 := by
  induction d generalizing i with
  | zero =>
    cases i with
    | zero => simpa [subAt, one] using v_nf
    | succ i => rfl
  | succ d ih =>
    cases i with
    | zero => rfl
    | succ i =>
      have h := ih (i := i)
      simpa [subAt, lift, VariableSpine.redexes_rename] using h

private theorem substituted_lambda_normal {d : Nat} {v f c : Term}
    (v_nf : redexes v = 0) (f_nf : redexes f = 0)
    (f_not_lam : ∀ z, f ≠ .lam z)
    (source : subst (subAt d v) f = .lam c) : redexes c = 0 := by
  cases f with
  | var i =>
    have h := subAt_normal d v i v_nf
    have source' : subAt d v i = .lam c := by simpa [subst] using source
    rw [source'] at h
    simpa [redexes] using h
  | lam b => exact (f_not_lam b rfl).elim
  | app f a => cases source

private theorem limits_aux (b v : Term) (d : Nat)
    (v_nf : redexes v = 0) (b_nf : redexes b = 0)
    (ready : ∃ w, Develop (subst (subAt d v) b) w ∧ redexes w = 0) :
    Limits v d b := by
  induction b generalizing d with
  | var i => trivial
  | lam c ih =>
    have c_nf : redexes c = 0 := by simpa [redexes] using b_nf
    obtain ⟨w, dw, w_nf⟩ := ready
    change Develop (.lam (subst (lift (subAt d v)) c)) w at dw
    cases dw with
    | @lam c C dc =>
      have body_nf : redexes C = 0 := by simpa [redexes] using w_nf
      exact ih (d := d + 1) c_nf ⟨_, dc, body_nf⟩
  | app f a ihf iha =>
    obtain ⟨f_nf, a_nf, f_not_lam⟩ := app_normal b_nf
    obtain ⟨w, dw, w_nf⟩ := ready
    change Develop (.app (subst (subAt d v) f) (subst (subAt d v) a)) w at dw
    rcases develop_app_normal dw w_nf with app_case | beta_case
    · rcases app_case with ⟨ff, aa, hF, hA, hw, hFnf, hAnf, hFnot⟩
      have lf := ihf d f_nf ⟨_, hF, hFnf⟩
      have la := iha d a_nf ⟨_, hA, hAnf⟩
      refine ⟨lf, la, ?_, ?_⟩
      · intro ret once
        rcases once with ⟨q, rfl⟩
        have hF' : Develop (.app (image d v) (subst (subAt d v) q)) ff := by
          simpa [subst, subAt_selected] using hF
        obtain ⟨z, hz⟩ := returns_once_lambda d ret hF' hFnf
        exact hFnot z hz
      · intro hf active
        subst f
        have v_shape : ∃ c, v = .lam c := by
          cases v with
          | var => simp [Active] at active
          | app f a => simp [Active] at active
          | lam c => exact ⟨c, rfl⟩
        obtain ⟨c, vc⟩ := v_shape
        obtain ⟨C, image_shape⟩ := image_lam_shape d c
        have hF' : Develop (.lam C) ff := by
          simpa [subst, subAt_selected, vc, image_shape] using hF
        obtain ⟨z, hz⟩ := develop_lam_shape hF'
        exact (hFnot z hz).elim
    · obtain ⟨c, C, U, source, dc, du, positive, endpoint, U_nf⟩ := beta_case
      have c_nf : redexes c = 0 :=
        substituted_lambda_normal v_nf f_nf f_not_lam source
      have c_eq : c = C := develop_normal dc c_nf
      have C_nf : redexes C = 0 := by simpa [← c_eq] using c_nf
      have df : Develop (subst (subAt d v) f) (.lam C) := by
        rw [source]
        exact .lam dc
      have lf := ihf d f_nf ⟨_, df, C_nf⟩
      have la := iha d a_nf ⟨_, du, U_nf⟩
      refine ⟨lf, la, ?_, ?_⟩
      · intro ret once
        rcases once with ⟨q, rfl⟩
        have source_app : subst (subAt d v) (.app (.var d) q) =
            .app (image d v) (subst (subAt d v) q) := by
          simp [subst, subAt_selected]
        rw [source_app] at source
        cases source
      · intro hf active
        subst f
        have image_eq : image d v = .lam c := by
          simpa [subst, subAt_selected] using source
        have active_image' := active_image d active
        rw [image_eq] at active_image'
        have active_c : redexes (inst c Term.identity) ≠ 0 := by
          simpa [Active] using active_image'
        have active_C : redexes (inst C Term.identity) ≠ 0 := by
          rw [← c_eq]
          exact active_c
        have endpoint_nf : redexes (inst C U) = 0 := by
          rw [← endpoint]
          exact w_nf
        have no_lambda_U : (∃ z, U = .lam z) → False := by
          intro hU
          obtain ⟨z, hz⟩ := hU
          have z_nf : redexes z = 0 := by
            rw [hz] at U_nf
            simpa [redexes] using U_nf
          have endpoint_id : redexes (inst C (.lam z)) = 0 := by
            rw [← hz]
            exact endpoint_nf
          exact active_C ((CriticalPositiveCall.identity_test C z z_nf).mp endpoint_id)
        refine ⟨?_, ?_, ?_⟩
        · intro z ha
          subst a
          have du' : Develop (.lam (subst (lift (subAt d v)) z)) U := by
            simpa [subst] using du
          exact no_lambda_U (develop_lam_shape du')
        · intro ha
          subst a
          have du' : Develop (image d v) U := by
            simpa [subst, subAt_selected] using du
          rw [image_eq] at du'
          exact no_lambda_U (develop_lam_shape du')
        · intro ret once
          rcases once with ⟨q, rfl⟩
          have du' : Develop (.app (image d v) (subst (subAt d v) q)) U := by
            simpa [subst, subAt_selected] using du
          exact no_lambda_U (returns_once_lambda d ret du' U_nf)

theorem limits {b v : Term} (nf : redexes b = 0) (ready : Ready b v) :
    Limits v 0 b := by
  obtain ⟨v_nf, w, dev, w_nf⟩ := ready
  apply limits_aux b v 0 v_nf nf
  exact ⟨w, by simpa [inst, subAt] using dev, w_nf⟩

