import FrontierResearch.Lowering.RoundPair

/-! Issue 188. Replace one unfinished input by its normal development
without changing the final result of the enclosing parallel round.
From formal run lake env lean -t 0 ../notes/2026-12-12-batch-transfer.lean -/
namespace BatchTransfer
open FrontierResearch FrontierResearch.Problem5 FrontierResearch.Lowering
open Subject SingleRedex FixedOperator NormalHead
open FreeHeadLowering (bottom)
open RoundPairTyping (dev_rename)
open RoundPairSupport (good_beta support)

private theorem keeps_lambda (f : Term) (maps : ∀ i, Develop (s i) (t i))
    (eq : subst s f = .lam c) : ∃ z, subst t f = .lam z := by
  cases f with
  | app => contradiction
  | lam => exact ⟨_,rfl⟩
  | var i =>
    have step := maps i
    change s i = .lam c at eq
    rw [eq] at step
    change ∃ z, t i = .lam z
    generalize t i = u at step ⊢
    cases step
    exact ⟨_,rfl⟩

/-- Any simultaneous family of normal developments may be performed
in advance, including below binders. The surrounding term is arbitrary. -/
theorem advance (b : Term) (maps : ∀ i, Develop (s i) (t i))
    (normal : ∀ i, redexes (t i) = 0) (dev : Develop (subst s b) w)
    (nf : redexes w = 0) : Develop (subst t b) w := by
  induction b generalizing s t w with
  | var i =>
    have eq : t i = w := Option.some.inj
      ((normalDevelopment_complete (maps i) (normal i)).symm.trans
        (normalDevelopment_complete dev nf))
    rw [←eq]
    exact .refl _
  | lam b ih =>
    change Develop (.lam (subst (lift s) b)) w at dev
    cases dev with
    | lam step =>
      apply Develop.lam
      apply ih (s := lift s) (t := lift t) _ _ step nf
      · rintro (_ | i)
        · exact .var _
        · exact dev_rename (maps i) _
      · rintro (_ | i)
        · rfl
        · simp [lift,VariableSpine.redexes_rename,normal]
  | app f a l r =>
    change Develop (.app (subst s f) (subst s a)) w at dev
    generalize eq : subst s f = F at dev
    cases dev with
    | app df da =>
      subst F
      unfold redexes at nf
      exact .app (l maps normal df (by omega)) (r maps normal da (by omega))
    | @beta c C _ A dc da used =>
      obtain ⟨op,arg,_⟩ := good_beta (e := fun _ => bottom) ⟨nf,by simp⟩ used
      have fn : Develop (subst t f) (.lam C) :=
        l maps normal (by rw [eq]; exact .lam dc) op.1
      have val := r maps normal da arg.1
      obtain ⟨z,head⟩ := keeps_lambda f maps eq
      change Develop (.app (subst t f) (subst t a)) _
      rw [head] at fn ⊢
      cases fn with
      | lam inner => exact .beta inner val used

theorem transfer (step : Develop v V) (nv : redexes V = 0)
    (dev : Develop (inst b v) w) (nf : redexes w = 0) : Develop (inst b V) w := by
  apply advance b (s := one v) (t := one V) _ _ dev nf
  · rintro (_ | i)
    · exact step
    · exact .var _
  · rintro (_ | i)
    · exact nv
    · rfl

/-- When x occurs, the hypothesis of #188 already gives the normal W
required in #187, with exactly the original final result. -/
theorem recover (used : 0 < occurrences 0 b)
    (dev : Develop (inst b v) w) (nf : redexes w = 0) :
    ∃ V, Develop v V ∧ redexes V = 0 ∧ Develop (inst b V) w := by
  obtain ⟨V,sub,good⟩ := support (fun _ => bottom) used dev ⟨nf,by simp⟩
  exact ⟨V,sub,good.1,transfer sub good.1 dev nf⟩

-- The unresolved call is in the body of a lambda. Its two copies
-- are used as operators under a binder in the original term.
private abbrev x := Term.var 0
private abbrev y := Term.var 1
private abbrev I := Term.identity
private abbrev v := Term.lam (.app I x)
private abbrev b := Term.lam (.app y (.app y x))
private theorem finish : Develop (inst b v) I := by
  have inner : Develop (.app I x) x := .beta (.refl x) (.refl x) (by decide)
  have once : Develop (.app v x) x := .beta inner (.refl x) (by decide)
  exact .lam (.beta inner once (by decide))

example : 0 < redexes v ∧ 0 < occurrences 0 b := by decide
theorem earlier : Develop (inst b I) I :=
  transfer (.lam (.beta (.refl x) (.refl x) (by decide))) rfl finish rfl

-- Free variables including index 3 are shifted under the binder.
example : Develop (inst (.lam y) (.var 3)) (.lam (.var 4)) :=
  transfer (v := .app I (.var 3)) (.beta (.refl x) (.refl (.var 3)) (by decide))
    rfl (.lam (.beta (.refl x) (.refl (.var 4)) (by decide))) rfl

#print axioms advance
#print axioms recover
#print axioms earlier
end BatchTransfer
