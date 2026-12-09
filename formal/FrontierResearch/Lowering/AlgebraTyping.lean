import FrontierResearch.Lowering.ProofAlgebra

/-! Generic whole-derivation transport through a closed constructor algebra.

The algebra supplies a carrier kind together with a visible projection.  Its
arrow and universal constructors may store additional information, but their
visible projections must recover the ordinary arrow and universal forms.
-/
namespace FrontierResearch.Lowering.AlgebraTyping

open Problem5 Problem5.Omega
open ProofAlgebra ProducersSyntax LocalKinding ConversionCore ConversionNormal

private theorem closed_rename {t : Ty} {k : Kind}
    (h : HasKind [] t k) (r : Nat → Nat) : t.rename r = t := by
  rw [← substVarRename, Shared.closed_omega_sub h]

private theorem closed_subst {t : Ty} {k : Kind}
    (h : HasKind [] t k) (s : Nat → Ty) : t.subst s = t :=
  Shared.closed_omega_sub h s

private theorem tr_rename (a : Algebra) (t : Ty) (r : Nat → Nat) :
    tr a (t.rename r) = (tr a t).rename r := by
  induction t generalizing r with
  | var => rfl
  | arr x y ihx ihy =>
      simp only [Ty.rename, tr, Ty.app.injEq]
      simp [closed_rename a.arrow_kind r, ihx, ihy]
  | all k b ih =>
      simp only [Ty.rename, tr]
      simp [closed_rename a.box_kind r, closed_rename a.view_kind (upRen r),
        ih (upRen r)]
  | abs k b ih =>
      simp [Ty.rename, tr, ih (upRen r)]
  | app f x ihf ihx =>
      simp only [Ty.rename, tr, ihf, ihx]

private theorem tr_subst (a : Algebra) (t : Ty) (s : Nat → Ty) :
    (tr a t).subst (fun i => tr a (s i)) = tr a (t.subst s) := by
  induction t generalizing s with
  | var => rfl
  | app f x ihf ihx => simp only [tr, Ty.subst, ihf, ihx]
  | arr x y ihx ihy =>
      simp only [tr, Ty.subst]
      rw [closed_subst a.arrow_kind, ihx, ihy]
  | abs k b ih =>
      simp only [tr, Ty.subst]
      have hs : ∀ i, liftSub (fun j => tr a (s j)) i =
          tr a (liftSub s i) := by
        intro i
        cases i with
        | zero => rfl
        | succ i =>
            simp only [liftSub]
            rw [tr_rename]
      have hs' : liftSub (fun j => tr a (s j)) =
          (fun i => tr a (liftSub s i)) := funext hs
      rw [hs', ih (liftSub s)]
  | all k b ih =>
      simp only [tr, Ty.subst]
      have hs : ∀ i, liftSub (fun j => tr a (s j)) i =
          tr a (liftSub s i) := by
        intro i
        cases i with
        | zero => rfl
        | succ i =>
            simp only [liftSub]
            rw [tr_rename]
      have hs' : liftSub (fun j => tr a (s j)) =
          (fun i => tr a (liftSub s i)) := funext hs
      rw [closed_subst a.box_kind, closed_subst a.view_kind, hs',
        ih (liftSub s)]

theorem tr_instantiate (a : Algebra) (body arg : Ty) :
    instantiate (tr a body) (tr a arg) = tr a (instantiate body arg) := by
  have eq : (fun i => tr a (match i with
      | 0 => arg
      | n+1 => .var n)) = (fun | 0 => tr a arg | n+1 => .var n) := by
    funext i
    cases i <;> rfl
  change (tr a body).subst (fun | 0 => tr a arg | n+1 => .var n) = _
  rw [← eq]
  exact tr_subst a body (fun | 0 => arg | n+1 => .var n)

theorem tr_kind (a : Algebra) (h : HasKind d t k) (e : List Kind) :
    HasKind (d.map (lift a) ++ e) (tr a t) (lift a k) := by
  induction h generalizing e with
  | var h =>
      exact HasKind.var (by
        rw [List.getElem?_append]
        split
        · exact Finite.map_getElem? (lift a) h
        · have hlt := (List.getElem?_eq_some_iff.mp h).1
          simp only [List.length_map] at *
          omega)
  | arr ha hb iha ihb =>
      exact .app (.app (omega_closed a.arrow_kind) (iha e)) (ihb e)
  | all h ih =>
      exact .app (omega_closed a.box_kind)
        (.all (.app (omega_closed a.view_kind) (ih e)))
  | abs h ih =>
      exact .abs (ih e)
  | app hf ha ihf iha =>
      exact .app (ihf e) (iha e)

theorem tr_conv (a : Algebra) (h : Conv x y) :
    Conv (tr a x) (tr a y) := by
  induction h with
  | refl => exact .refl
  | sym h ih => exact .sym ih
  | trans h₁ h₂ ih₁ ih₂ => exact .trans ih₁ ih₂
  | app h₁ h₂ ih₁ ih₂ => exact .app ih₁ ih₂
  | abs h ih => exact .abs ih
  | arr h₁ h₂ ih₁ ih₂ => exact .app (.app .refl ih₁) ih₂
  | all h ih => exact .app .refl (.all (.app .refl ih))
  | @beta k body arg =>
      change Conv
        (.app (.abs (lift a k) (tr a body)) (tr a arg))
        (tr a (instantiate body arg))
      rw [← tr_instantiate]
      exact .beta

theorem visible_kind (a : Algebra) (h : HasKind d t .star) (e : List Kind) :
    HasKind (d.map (lift a) ++ e) (visible a t) .star :=
  .app (omega_closed a.view_kind) (tr_kind a h e)

theorem visible_rename (a : Algebra) (t : Ty) (r : Nat → Nat) :
    visible a (t.rename r) = (visible a t).rename r := by
  unfold visible
  simp only [tr_rename, Ty.rename]
  rw [closed_rename a.view_kind r]

theorem visible_instantiate (a : Algebra) (body arg : Ty) :
    instantiate (visible a body) (tr a arg) =
      visible a (instantiate body arg) := by
  unfold instantiate visible
  simp only [Ty.subst]
  rw [closed_subst a.view_kind]
  have eq : (fun i => tr a (match i with
      | 0 => arg
      | n+1 => .var n)) = (fun | 0 => tr a arg | n+1 => .var n) := by
    funext i
    cases i <;> rfl
  have h := tr_subst a body (fun | 0 => arg | n+1 => .var n)
  rw [eq] at h
  exact congrArg (Ty.app a.view) h

theorem tr_typing (a : Algebra) (h : HasType d g m t) (e : List Kind) :
    HasType (d.map (lift a) ++ e) (g.map (visible a)) m (visible a t) := by
  induction h generalizing e with
  | var look hk =>
      exact HasType.var (by
        simp only [List.getElem?_map, look, Option.map_some])
        (visible_kind a hk e)
  | lam ha body ih =>
      have typed := ih e
      have lam := HasType.lam (visible_kind a ha e) typed
      exact HasType.conv lam
        (Conv.sym (a.view_arrow (tr a _) (tr a _)))
        (visible_kind a (LocalKinding.proper (.lam ha body)) e)
  | app hf hu ihf ihu =>
      have fn := ihf e
      have arg := ihu e
      cases LocalKinding.proper hf with
      | arr hfa hfb =>
          have fn' := HasType.conv fn
            (a.view_arrow (tr a _) (tr a _))
            (HasKind.arr (visible_kind a hfa e) (visible_kind a hfb e))
          exact HasType.app fn' arg
  | @gen k d m b g body ih =>
      have typed : HasType (lift a k :: d.map (lift a) ++ e)
          ((g.map (visible a)).map (Ty.rename Nat.succ)) m (visible a b) := by
        simpa only [List.map_cons, List.map_map, Function.comp_def, visible_rename] using ih e
      have generated : HasType (d.map (lift a) ++ e) (g.map (visible a)) m
          (.all (lift a k) (visible a b)) := HasType.gen typed
      exact HasType.conv generated
        (Conv.sym (a.view_box _))
        (visible_kind a (.all (LocalKinding.proper body)) e)
  | inst body ha ih =>
      cases LocalKinding.proper body with
      | all hbody =>
          have scheme := HasType.conv (ih e)
            (a.view_box (.all (lift a _) (visible a _)))
            (.all (visible_kind a hbody e))
          have result := HasType.inst scheme (tr_kind a ha e)
          rw [visible_instantiate] at result
          exact result
  | conv body cv hk ih =>
      exact HasType.conv (ih e) (Conv.app .refl (tr_conv a cv))
        (visible_kind a hk e)

end FrontierResearch.Lowering.AlgebraTyping
