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
open ConversionCore ConversionNormal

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

private theorem rename_oneSub (t x : Ty) :
    (t.rename Nat.succ).subst (oneSub x) = t := by
  rw [tySR]
  have vars : (fun i => oneSub x (Nat.succ i)) = Ty.var := by
    funext i
    rfl
  rw [vars, tyIdentity]

private theorem choose_app_beta (r : Kind) (sel : Ty) (v : Fin n → Ty) (x : Ty) :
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
    · exact rename_oneSub sel x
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
      exact obsRel_pre r hr (choose_app_beta r (projection i) v x)
        (obsRel_post r hr (ihr hr (fun j => .app (v j) x) i)
          (.app .refl xy))

private abbrev RelEnv (d : List Kind) (s t : Nat → Ty) :=
  ∀ (ρ : Nat → Nat) {i k}, d[i]? = some k →
    ObsRel k ((s i).rename ρ) ((t i).rename ρ)

private theorem projection_rename (i : Fin n) (ρ : Nat → Nat) :
    (projection i).rename ρ = projection i := by
  calc
    (projection i).rename ρ =
        (projection i).subst (fun j => .var (ρ j)) :=
      (ConversionNormal.substVarRename (projection i) ρ).symm
    _ = projection i := Shared.closed_sub (projection_kind (d := []) i) _

private theorem env_lift (q : Kind) [F1.FirstKind q]
    (env : RelEnv d s t) :
    RelEnv (q :: d) (liftSub s) (liftSub t) := by
  intro ρ i k entry
  cases i with
  | zero =>
      cases Option.some.inj entry
      simpa [liftSub] using
        (obsRel_conv q inferInstance (convRename (.refl : Conv (.var 0) (.var 0)) ρ))
  | succ i =>
      have tail := env (fun j => ρ (Nat.succ j)) (i := i) entry
      simpa [liftSub, tyRR] using tail

private theorem initial_env (ctx : F1.FirstContext d) (k : Kind) [F1.FirstKind k]
    (v : Fin n → Ty) (i : Fin n) :
    RelEnv (k :: d) (oneSub (choose k (projection i) v)) (oneSub (v i)) := by
  intro ρ j q entry
  cases j with
  | zero =>
      cases Option.some.inj entry
      have picked := choose_obs k inferInstance (fun j => (v j).rename ρ) i
      simpa [oneSub, choose_rename, projection_rename] using picked
  | succ j =>
      have look : d[j]? = some q := by simpa using entry
      have first := Inhabitation.first_context_kind ctx look
      exact obsRel_conv q first (ConversionNormal.convRename .refl ρ)

private theorem beta_sub (b : Ty) (s : Nat → Ty) (x : Ty) :
    Conv (.app (.abs .star (b.subst (liftSub s))) x)
      (b.subst (pushSub s id x)) := by
  rw [← instantiateAbsSub]
  have h : upRen id = id := by funext i; cases i <;> rfl
  rw [h, renameId]
  exact .beta

private theorem fundamental (h : F1.HasKind d m k) {s t : Nat → Ty}
    (env : RelEnv d s t) :
    ObsRel k (m.subst s) (m.subst t) := by
  induction h generalizing s t with
  | var look =>
      simpa [Ty.subst, renameId] using env id look
  | arr _ _ l r => exact .arr (l env) (r env)
  | all _ ih =>
      simpa only [Ty.subst] using (.all (ih (env_lift _ env)))
  | @abs q d b _ hb ih =>
      intro x y related
      have ext : RelEnv (.star :: d) (pushSub s id x) (pushSub t id y) := by
        intro ρ i j entry
        cases i with
        | zero =>
            cases Option.some.inj entry
            exact obsRel_conv .star inferInstance (convRename related ρ)
        | succ i =>
            simpa [pushSub, renameId] using env ρ entry
      exact obsRel_pre _ inferInstance (beta_sub b s x)
        (obsRel_post _ inferInstance (ih ext) (beta_sub b t y).sym)
  | app _ _ f u =>
      exact (f env) (u env)

private theorem column_env (low : F1.FirstContext ks) (ctx : F1.FirstContext d)
    (v : Fin ks.length → Fin n → Ty) (i : Fin n) :
    RelEnv (ks ++ d)
      (prefixSub (List.ofFn (fun j => choose (ks.get j) (projection i) (v j))))
      (prefixSub (List.ofFn (fun j => v j i))) := by
  induction ks with
  | nil =>
    intro ρ j k look
    exact obsRel_conv k (Inhabitation.first_context_kind ctx look) .refl
  | cons k ks ih =>
    intro ρ j q look
    simp only [List.ofFn_succ]
    cases j with
    | zero =>
      obtain rfl := Option.some.inj look
      have picked := choose_obs k low.1 (fun l => (v 0 l).rename ρ) i
      simpa [prefixSub, choose_rename, projection_rename] using picked
    | succ j =>
      exact ih low.2 (fun l => v l.succ) ρ look

/-- One selector chooses a whole row of constructor inputs. After simultaneous
substitution, every proper first-order body observes the chosen row, including
a body that uses the same position several times. -/
theorem observes_columns (low : F1.FirstContext ks) (ctx : F1.FirstContext d)
    (v : Fin ks.length → Fin n → Ty) (i : Fin n) (hb : F1.HasKind (ks ++ d) b .star) :
    Conv (b.subst (prefixSub (List.ofFn (fun j => choose (ks.get j) (projection i) (v j)))))
      (b.subst (prefixSub (List.ofFn (fun j => v j i)))) :=
  fundamental hb (column_env low ctx v i)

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

/-! The logical relation above is the whole observational argument: at
    `★` it is ordinary constructor conversion, while at an arrow it permits
    related arguments on the two sides.  The explicit first-order context is
    needed only to justify the untouched variables of the body. -/

/-- A first-order body cannot distinguish the pointwise-selected input. -/
theorem observes (ctx : F1.FirstContext d) (k : Kind) [F1.FirstKind k]
    (v : Fin n → Ty) (vKind : ∀ j, F1.HasKind d (v j) k)
    (b : Ty) (hb : F1.HasKind (k :: d) b .star) (i : Fin n) :
    Conv (instantiate b (choose k (projection i) v))
      (instantiate b (v i)) := by
  have picked : F1.HasKind d (choose k (projection i) v) k :=
    choose_kind k (projection i) v (projection_kind (d := d) i) vKind
  change Conv (b.subst (oneSub (choose k (projection i) v)))
    (b.subst (oneSub (v i)))
  exact fundamental hb (initial_env ctx k v i)

/-- The same observation replayed as a kernel-checked F₁ conversion. -/
theorem observes_f1 (ctx : F1.FirstContext d) (k : Kind) [F1.FirstKind k]
    (v : Fin n → Ty) (vKind : ∀ j, F1.HasKind d (v j) k)
    (b : Ty) (hb : F1.HasKind (k :: d) b .star) (i : Fin n) :
    F1.Conv d .star (instantiate b (choose k (projection i) v))
      (instantiate b (v i)) := by
  apply ConversionReflection.reflect_conv
    (F1.Boundary.kind_instantiate hb
      (choose_kind k (projection i) v (projection_kind (d := d) i) vKind))
    (F1.Boundary.kind_instantiate hb (vKind i))
  exact observes ctx k v vKind b hb i

end FrontierResearch.Lowering.PointwiseChoice
