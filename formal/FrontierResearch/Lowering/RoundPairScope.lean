import FrontierResearch.Lowering.RoundPairTyping

/-! Carry the first-round environment under a binder. The two shifts
matter independently. The new lambda changes term indices. Its
generalized domain, when used, also changes free type indices. -/
namespace FrontierResearch.Lowering.RoundPairScope
open RoundPairTyping

open Problem5 Problem5.Omega Subject SingleRedex FixedOperator
open FreeHeadLowering (bottom)
open UniformArrowOperand (calls)
open NormalHead (Develop)

private theorem calls_rename (r : Nat → Nat) (i : Nat)
    (hr : ∀ j, r j = i ↔ j = i) (m : Term) :
    calls i (rename r m) = calls i m := by
  induction m generalizing r i with
  | var j =>
    rfl
  | lam b ih =>
    have hr' : ∀ j, upRen r j = i + 1 ↔ j = i + 1 := by
      intro j
      cases j with
      | zero => simp [upRen]
      | succ j => simpa [upRen] using hr j
    change calls (i + 1) (rename (upRen r) b) = calls (i + 1) b
    exact ih (upRen r) (i + 1) hr'
  | app f u ihf ihu =>
    have hf : decide (rename r f = .var i) = decide (f = .var i) := by
      cases f with
      | var j => simp [rename, hr j]
      | lam b => simp [rename]
      | app f u => simp [rename]
    change (decide (rename r f = .var i) || calls i (rename r f) ||
      calls i (rename r u)) =
      (decide (f = .var i) || calls i f || calls i u)
    rw [hf, ihf r i hr, ihu r i hr]

private theorem calls_shift (m : Term) :
    calls 0 (rename (upRen Nat.succ) m) = calls 0 m := by
  apply calls_rename (upRen Nat.succ) 0
  intro j
  cases j <;> simp [upRen]

private theorem result_bind_shift (h : Result (extendTypes bottom e) c r) :
    Result (extendTypes bottom (extendTypes bottom e)) (rename (upRen Nat.succ) c) r := by
  cases c with
  | var i => cases i <;> simpa [Result, rename, extendTypes, upRen] using h
  | lam c => trivial
  | app f u => simpa [Result, rename] using h

private theorem result_fresh_bind_shift (h : Result (fresh e) c r) :
    Result (fresh (extendTypes bottom e)) (rename (upRen Nat.succ) c) r := by
  cases c with
  | var i => cases i <;> simpa [Result, rename, fresh, extendTypes, upRen] using h
  | lam c => trivial
  | app f u => simpa [Result, rename] using h

private theorem result_bind_fresh_shift (h : Result (extendTypes bottom e) c r)
    (hc : calls 0 c = true) :
    Result (extendTypes bottom (fresh e)) (rename (upRen Nat.succ) c) (Ty.rename Nat.succ r) := by
  cases c with
  | var i => simp [calls] at hc
  | lam c => trivial
  | app f u =>
    have hp : r = bottom := h
    have hp' := congrArg (Ty.rename Nat.succ) hp
    simpa [Result, rename, Ty.rename, upRen, bottom] using hp'

private theorem result_fresh_shift (h : Result (fresh e) c r) :
    Result (fresh (fresh e)) (rename (upRen Nat.succ) c)
      (Ty.rename (upRen Nat.succ) r) := by
  cases c with
  | var i =>
    cases i with
    | zero =>
      have hp := h
      have hp' := congrArg (Ty.rename (upRen Nat.succ)) hp
      simpa [Result, rename, fresh, extendTypes, Ty.rename, upRen] using hp'
    | succ i =>
      change r = (e i).rename Nat.succ at h
      subst r
      change Ty.rename (upRen Nat.succ) (Ty.rename Nat.succ (e i)) =
        Ty.rename Nat.succ (Ty.rename Nat.succ (e i))
      rw [ConversionCore.tyRR, ConversionCore.tyRR]
      rfl
  | lam c => trivial
  | app f u =>
    have hp : r = bottom := h
    have hp' := congrArg (Ty.rename (upRen Nat.succ)) hp
    simpa [Result, rename, Ty.rename, upRen, bottom] using hp'

private theorem scheme_bind_shift (h : Scheme e c p) :
    Scheme (extendTypes bottom e) (rename (upRen Nat.succ) c) p := by
  unfold Scheme at h ⊢
  by_cases hc : calls 0 c = true
  · rw [if_pos hc] at h
    have hc' : calls 0 (rename (upRen Nat.succ) c) = true := by
      rw [calls_shift]
      exact hc
    rw [if_pos hc']
    obtain ⟨r, hp, hr⟩ := h
    exact ⟨r, hp, result_bind_shift hr⟩
  · rw [if_neg hc] at h
    have hc' : ¬ calls 0 (rename (upRen Nat.succ) c) = true := by
      intro hc'
      apply hc
      rwa [calls_shift] at hc'
    rw [if_neg hc']
    obtain ⟨r, hp, hr⟩ := h
    exact ⟨r, hp, result_fresh_bind_shift hr⟩

private theorem scheme_fresh_shift (h : Scheme e c p) :
    Scheme (fresh e) (rename (upRen Nat.succ) c) (Ty.rename Nat.succ p) := by
  unfold Scheme at h ⊢
  by_cases hc : calls 0 c = true
  · rw [if_pos hc] at h
    have hc' : calls 0 (rename (upRen Nat.succ) c) = true := by
      rw [calls_shift]
      exact hc
    rw [if_pos hc']
    obtain ⟨r, hp, hr⟩ := h
    refine ⟨Ty.rename Nat.succ r, ?_, result_bind_fresh_shift hr hc⟩
    simpa [Ty.rename, upRen, bottom] using congrArg (Ty.rename Nat.succ) hp
  · rw [if_neg hc] at h
    have hc' : ¬ calls 0 (rename (upRen Nat.succ) c) = true := by
      intro hc'
      apply hc
      rwa [calls_shift] at hc'
    rw [if_neg hc']
    obtain ⟨r, hp, hr⟩ := h
    refine ⟨Ty.rename (upRen Nat.succ) r, ?_, result_fresh_shift hr⟩
    simpa [Ty.rename, upRen] using congrArg (Ty.rename Nat.succ) hp

private theorem fits_bind_shift (h : Fits e m w p) :
    Fits (extendTypes bottom e) (rename Nat.succ m) (rename Nat.succ w) p := by
  constructor
  · cases w with
    | var i => cases i <;> simpa [Result, rename, extendTypes, upRen] using h.1
    | lam c => trivial
    | app f u => simpa [Result, rename] using h.1
  · intro b c hm hw
    cases m with
    | var i => cases hm
    | app f u => cases hm
    | lam mb =>
      cases w with
      | var i => cases hw
      | app f u => cases hw
      | lam wc =>
        cases hm
        cases hw
        exact scheme_bind_shift (h.2 _ _ rfl rfl)

private theorem fits_fresh_shift (h : Fits e m w p) :
    Fits (fresh e) (rename Nat.succ m) (rename Nat.succ w) (Ty.rename Nat.succ p) := by
  constructor
  · cases w with
    | var i =>
      have hp := h.1
      have hp' := congrArg (Ty.rename Nat.succ) hp
      simpa [Result, rename, fresh, extendTypes, Ty.rename, upRen, bottom] using hp'
    | lam c => trivial
    | app f u =>
      have hp : p = bottom := h.1
      have hp' := congrArg (Ty.rename Nat.succ) hp
      simpa [Result, rename, Ty.rename, upRen, bottom] using hp'
  · intro b c hm hw
    cases m with
    | var i => cases hm
    | app f u => cases hm
    | lam mb =>
      cases w with
      | var i => cases hw
      | app f u => cases hw
      | lam wc =>
        cases hm
        cases hw
        exact scheme_fresh_shift (h.2 _ _ rfl rfl)

theorem under_bottom (env : Env d g e s (.lam b)) :
    Env d (bottom :: g) (extendTypes bottom e) (lift s) b := by
  intro i use
  cases i with
  | zero =>
    refine ⟨bottom, .var 0, by simp, ?_, ?_, rfl, ?_⟩
    · exact .all (.var rfl)
    · exact .var 0
    · exact ⟨rfl, by intro _ _ hm _; cases hm⟩
  | succ i =>
    have old : 0 < occurrences i (.lam b) := by simpa [occurrences] using use
    obtain ⟨p, w, look, kp, dev, normal, fits⟩ := env i old
    refine ⟨p, rename Nat.succ w, ?_, kp, ?_, ?_, ?_⟩
    · simpa using look
    · simpa [Subject.lift] using dev_rename dev Nat.succ
    · simpa [VariableSpine.redexes_rename] using normal
    · simpa [Subject.lift] using fits_bind_shift fits

theorem under_fresh (env : Env d g e s (.lam b)) :
    Env (.star :: d) (.var 0 :: g.map (Ty.rename Nat.succ))
      (fresh e) (lift s) b := by
  intro i use
  cases i with
  | zero =>
    refine ⟨.var 0, .var 0, by simp, ?_, ?_, rfl, ?_⟩
    · exact .var rfl
    · exact .var 0
    · exact ⟨rfl, by intro _ _ hm _; cases hm⟩
  | succ i =>
    have old : 0 < occurrences i (.lam b) := by simpa [occurrences] using use
    obtain ⟨p, w, look, kp, dev, normal, fits⟩ := env i old
    have look' : (g.map (Ty.rename Nat.succ))[i]? =
        some (Ty.rename Nat.succ p) := by
      exact Finite.map_getElem? (Ty.rename Nat.succ) look
    refine ⟨Ty.rename Nat.succ p, rename Nat.succ w, ?_, ?_, ?_, ?_, ?_⟩
    · simpa using look'
    · exact F1.Boundary.kind_rename kp (fun {_ _} h => by simpa using h)
    · simpa [Subject.lift] using dev_rename dev Nat.succ
    · simpa [VariableSpine.redexes_rename] using normal
    · simpa [Subject.lift] using fits_fresh_shift fits

theorem fresh_good (h : Good e (.lam c)) (noCall : calls 0 c = false) :
    Good (fresh e) c := by
  refine ⟨h.1, ?_⟩
  intro i hit
  cases i with
  | zero =>
    have bad : calls 0 c = true := by simpa [calls] using hit
    rw [noCall] at bad
    cases bad
  | succ i =>
    have old : calls i (.lam c) = true := by simpa [calls] using hit
    have bottom_old := h.2 i old
    have shifted := congrArg (Ty.rename Nat.succ) bottom_old
    simpa [fresh, extendTypes, Ty.rename, upRen, bottom] using shifted

end FrontierResearch.Lowering.RoundPairScope
