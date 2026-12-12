import FrontierResearch.Lowering.BatchSpec

/-! Each eligible input forces restrictions at every call in the body.
Even a contraction around a call must leave its developed argument normal.
The depth d tracks the index of the parameter below nested binders. -/
namespace FrontierResearch.Lowering.BatchShape
open BatchSpec

open Problem5 Problem5.Omega Subject SingleRedex FixedOperator
open FreeHeadLowering (bottom)
open NormalHead (Develop)
open NormalHead (normalDevelopment_complete)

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

private theorem develop_app_normal {f a w : Term} (d : Develop (.app f a) w)
    (normal : redexes w = 0) :
    (∃ F A, Develop f F ∧ Develop a A ∧ w = .app F A ∧
        redexes F = 0 ∧ redexes A = 0 ∧ ∀ c, F ≠ .lam c) ∨
      (∃ c C U, f = .lam c ∧ Develop c C ∧ Develop a U ∧
        0 < occurrences 0 C ∧ w = inst C U ∧ redexes C = 0 ∧ redexes U = 0) := by
  cases d with
  | @app f F a A df da =>
    obtain ⟨F_nf, A_nf, F_not_lam⟩ := app_normal normal
    exact Or.inl ⟨F, A, df, da, rfl, F_nf, A_nf, F_not_lam⟩
  | @beta c C u U dc du positive =>
    have h := RoundPairSupport.good_beta (e := fun _ => bottom) ⟨normal,by simp⟩ positive
    exact Or.inr ⟨c, C, U, rfl, dc, du, positive, rfl, h.1.1, h.2.1.1⟩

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
    obtain ⟨f_nf, a_nf, _⟩ := app_normal b_nf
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
    · obtain ⟨c, C, U, source, dc, du, _, endpoint, C_nf, U_nf⟩ := beta_case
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
        simp only [subst,subAt_selected] at source
        have c_nf : redexes c = 0 := by
          have h := (image_redexes d v).trans v_nf
          rw [source] at h
          exact h
        have c_eq : c = C := Option.some.inj
          ((normalDevelopment_complete (.refl _) c_nf).symm.trans
            (normalDevelopment_complete dc C_nf))
        have hit := active_image d active
        rw [source,c_eq] at hit
        have neutral : ∀ z, U ≠ .lam z := by
          rintro z rfl
          rw [endpoint] at w_nf
          exact hit ((CriticalPositiveCall.identity_test C z U_nf).mp w_nf)
        refine ⟨?_,?_,?_⟩
        · rintro z rfl
          obtain ⟨_,hz⟩ := develop_lam_shape du
          exact neutral _ hz
        · rintro rfl
          simp only [subst,subAt_selected,source] at du
          obtain ⟨_,hz⟩ := develop_lam_shape du
          exact neutral _ hz
        · rintro ret ⟨q,rfl⟩
          simp only [subst,subAt_selected] at du
          obtain ⟨_,hz⟩ := returns_once_lambda d ret du U_nf
          exact neutral _ hz

theorem limits {b v : Term} (nf : redexes b = 0) (ready : Ready b v) :
    Limits v 0 b := by
  obtain ⟨v_nf, w, dev, w_nf⟩ := ready
  apply limits_aux b v 0 v_nf nf
  exact ⟨w, by simpa [inst, subAt] using dev, w_nf⟩

end FrontierResearch.Lowering.BatchShape
