import FrontierResearch.Lowering.GenericInterfaceSelectors
import FrontierResearch.Lowering.LocalKinding

/-! Pointwise selector choice for first-order constructor kinds.

    A selector is an ordinary n-ary constructor on proper types.  At a
    first-order kind, choose applies that selector pointwise under each
    proper binder.  Thus the chosen constructor is well-kinded at the
    original kind, although it is generally only observationally equal to
    the selected input after a well-kinded body is instantiated. -/
namespace FrontierResearch.Lowering.PointwiseChoice

open Problem5 Problem5.Omega
open GenericInterfaceSelectors
open FiniteClients
open ConversionCore

/-- Select one of finitely many constructors pointwise at a first-order kind.
The recursive branch weakens the selector and every input below the newly
introduced proper binder. -/
def choose : (k : Kind) → Ty → (Fin n → Ty) → Ty
  | .star, sel, v => applyVector sel v
  | .arr q r, sel, v =>
      .abs q (choose r (sel.rename Nat.succ)
        (fun i => .app ((v i).rename Nat.succ) (.var 0)))

private theorem applyArgs_sub (f : Ty) (args : List Ty) (s : Nat → Ty) :
    (applyArgs f args).subst s = applyArgs (f.subst s) (args.map (Ty.subst s)) := by
  induction args with
  | nil => rfl
  | cons a as ih => exact congrArg (fun t => Ty.app t (a.subst s)) ih

private theorem applyVector_sub (f : Ty) (v : Fin n → Ty) (s : Nat → Ty) :
    (applyVector f v).subst s =
      applyVector (f.subst s) (fun i => (v i).subst s) := by
  unfold applyVector
  rw [applyArgs_sub]
  rw [List.map_ofFn]
  simp only [Function.comp_def]

private theorem subst_rename_lift (t : Ty) (s : Nat → Ty) :
    (t.rename Nat.succ).subst (liftSub s) = (t.subst s).rename Nat.succ := by
  calc
    (t.rename Nat.succ).subst (liftSub s) =
        t.subst (fun i => liftSub s (Nat.succ i)) :=
      ConversionCore.tySR t Nat.succ (liftSub s)
    _ = t.subst (fun i => (s i).rename Nat.succ) := by
      congr 1
    _ = (t.subst s).rename Nat.succ :=
      (ConversionCore.tyRS t s Nat.succ).symm

/-- Substitution commutes with pointwise choice, including below binders. -/
theorem choose_sub (k : Kind) (sel : Ty) (v : Fin n → Ty) (s : Nat → Ty) :
    (choose k sel v).subst s =
      choose k (sel.subst s) (fun i => (v i).subst s) := by
  induction k generalizing sel v s with
  | star => exact applyVector_sub sel v s
  | arr q r ihq ihr =>
      simp only [choose, Ty.subst]
      apply congrArg (Ty.abs q)
      rw [ihr (sel := sel.rename Nat.succ)
        (v := fun i => .app ((v i).rename Nat.succ) (.var 0)) (s := liftSub s)]
      congr 1
      · exact subst_rename_lift sel s
      · funext i
        simp only [Ty.subst]
        rw [subst_rename_lift]
        rfl

private theorem applyArgs_rename (f : Ty) (args : List Ty) (r : Nat → Nat) :
    (applyArgs f args).rename r =
      applyArgs (f.rename r) (args.map (Ty.rename r)) := by
  induction args with
  | nil => rfl
  | cons a as ih => exact congrArg (fun t => Ty.app t (a.rename r)) ih

private theorem choose_rename (k : Kind) (sel : Ty) (v : Fin n → Ty)
    (ρ : Nat → Nat) :
    (choose k sel v).rename ρ =
      choose k (sel.rename ρ) (fun i => (v i).rename ρ) := by
  induction k generalizing sel v ρ with
  | star =>
      unfold choose applyVector
      rw [applyArgs_rename]
      simp only [List.map_ofFn, Function.comp_def]
  | arr q r ihq ihr =>
      simp only [choose, Ty.rename]
      congr 1
      rw [ihr (ρ := upRen ρ)]
      congr 1
      · simp [tyRR, upRen]
      · funext i
        simp [Ty.rename, tyRR, upRen]

private theorem pointSub_lookup (p j : Nat) (x : Ty) :
    liftSubN p (oneSub x) j =
      if h : j < p then .var j
      else if h : j = p then renameDepth p x
      else .var (j - 1) := by
  induction p generalizing j with
  | zero =>
      cases j <;> simp [liftSubN, oneSub, renameDepth]
  | succ p ih =>
      cases j with
      | zero => rfl
      | succ j =>
          change (liftSubN p (oneSub x) j).rename Nat.succ = _
          by_cases h : j < p
          · have ih' : liftSubN p (oneSub x) j = .var j := by
              simpa [h] using ih j
            rw [ih']
            have hs : Nat.succ j < Nat.succ p := Nat.succ_lt_succ h
            rw [dif_pos hs]
            rfl
          · by_cases e : j = p
            · subst j
              rw [ih p]
              simp [h, renameDepth]
            · have ih' := ih j
              have ih'' : liftSubN p (oneSub x) j = .var (j - 1) := by
                simpa [h, e] using ih j
              rw [ih'']
              have hs : ¬ Nat.succ j < Nat.succ p := by omega
              have he : ¬ Nat.succ j = Nat.succ p := by
                intro eq
                exact e (Nat.succ.inj eq)
              rw [dif_neg hs, dif_neg he]
              have hj : j = (j - 1) + 1 := by omega
              change Ty.var (Nat.succ (j - 1)) = Ty.var j
              congr 1
              omega

private def ObsRel : Kind → Ty → Ty → Prop
  | .star, a, b => Conv a b
  | .arr q r, a, b => ∀ {x y}, ObsRel q x y → ObsRel r (.app a x) (.app b y)

private theorem first_parts (h : F1.FirstKind (.arr q r)) :
    q = .star ∧ F1.FirstKind r := by
  have hk := h.ok
  cases q with
  | star => exact ⟨rfl, ⟨by simpa [F1.firstKind] using hk⟩⟩
  | arr q q' => simp [F1.firstKind] at hk

private theorem obsRel_pre (k : Kind) (first : F1.FirstKind k)
    {a b c : Ty} (ab : Conv a b) (bc : ObsRel k b c) : ObsRel k a c := by
  induction k generalizing a b c with
  | star => exact ab.trans bc
  | arr q r ihq ihr =>
      obtain ⟨rfl, hr⟩ := first_parts first
      intro x y xy
      exact ihr hr (.app ab xy) (bc (x := y) (y := y) .refl)

private theorem obsRel_post (k : Kind) (first : F1.FirstKind k)
    {a b c : Ty} (ab : ObsRel k a b) (bc : Conv b c) : ObsRel k a c := by
  induction k generalizing a b c with
  | star => exact ab.trans bc
  | arr q r ihq ihr =>
      obtain ⟨rfl, hr⟩ := first_parts first
      intro x y xy
      exact ihr hr (ab xy) (.app bc .refl)

private theorem obsRel_conv (k : Kind) (first : F1.FirstKind k)
    {a b : Ty} (h : Conv a b) : ObsRel k a b := by
  induction k generalizing a b with
  | star => exact h
  | arr q r ihq ihr =>
      obtain ⟨rfl, hr⟩ := first_parts first
      intro x y xy
      exact ihr hr (.app h xy)

private theorem closed_rename_inst (sel : Ty) (closed : ∀ s, sel.subst s = sel)
    (x : Ty) : (sel.rename Nat.succ).subst (oneSub x) = sel := by
  rw [tySR]
  have vars : (fun i => oneSub x (Nat.succ i)) = Ty.var := by
    funext i
    rfl
  rw [vars, tyIdentity]

private theorem rename_oneSub (t x : Ty) :
    (t.rename Nat.succ).subst (oneSub x) = t := by
  rw [tySR]
  have vars : (fun i => oneSub x (Nat.succ i)) = Ty.var := by
    funext i
    rfl
  rw [vars, tyIdentity]

private theorem choose_app_beta (r : Kind) (sel : Ty) (v : Fin n → Ty)
    (closed : ∀ s, sel.subst s = sel) (x : Ty) :
    Conv (.app (choose (.arr .star r) sel v) x)
      (choose r sel (fun i => .app (v i) x)) := by
  have beta : Conv
      (.app (.abs .star
        (choose r (sel.rename Nat.succ)
          (fun i => .app ((v i).rename Nat.succ) (.var 0)))) x)
      (instantiate
        (choose r (sel.rename Nat.succ)
          (fun i => .app ((v i).rename Nat.succ) (.var 0))) x) := .beta
  have body : instantiate
      (choose r (sel.rename Nat.succ)
        (fun i => .app ((v i).rename Nat.succ) (.var 0))) x =
      choose r sel (fun i => .app (v i) x) := by
    unfold instantiate
    rw [choose_sub]
    congr 1
    · exact closed_rename_inst sel closed x
    · funext i
      change Ty.app (((v i).rename Nat.succ).subst (oneSub x)) x = Ty.app (v i) x
      rw [rename_oneSub]
  exact body ▸ beta

private theorem choose_obs (k : Kind) (first : F1.FirstKind k)
    (v : Fin n → Ty) (i : Fin n) :
    ObsRel k (choose k (projection i) v) (v i) := by
  induction k generalizing v i with
  | star => exact selects_raw i v
  | arr q r ihq ihr =>
      obtain ⟨rfl, hr⟩ := first_parts first
      intro x y xy
      have closed : ∀ s, (projection i).subst s = projection i :=
        Shared.closed_sub (projection_kind (d := []) i)
      exact obsRel_pre r hr (choose_app_beta r (projection i) v closed x)
        (obsRel_post r hr (ihr hr (fun j => .app (v j) x) i)
          (.app .refl xy))

private theorem choose_kind_of (k : Kind) (first : F1.FirstKind k)
    (sel : Ty) (v : Fin n → Ty)
    (selKind : F1.HasKind d sel (arrows n .star))
    (vKind : ∀ i, F1.HasKind d (v i) k) :
    F1.HasKind d (choose k sel v) k := by
  induction k generalizing d sel v with
  | star =>
      apply apply_kind (args := List.ofFn v) (k := .star) (by simpa using selKind)
      intro a ha
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
      exact vKind i
  | arr q r ihq ihr =>
      obtain ⟨rfl, hr⟩ := first_parts first
      apply F1.HasKind.abs
      apply ihr hr
      · exact F1.Boundary.kind_rename selKind (fun {_ _} hi => hi)
      · intro i
        exact .app (F1.Boundary.kind_rename (vKind i) (fun {_ _} hi => hi)) (.var rfl)

/-- Kinding of the pointwise choice in the same first-order context. -/
theorem choose_kind (k : Kind) [F1.FirstKind k]
    (sel : Ty) (v : Fin n → Ty)
    (selKind : F1.HasKind d sel (arrows n .star))
    (vKind : ∀ i, F1.HasKind d (v i) k) :
    F1.HasKind d (choose k sel v) k :=
  choose_kind_of k inferInstance sel v selKind vKind

end FrontierResearch.Lowering.PointwiseChoice
