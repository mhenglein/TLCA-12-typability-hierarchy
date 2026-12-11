import FrontierResearch.Lowering.OmegaConstructorModel

/-! Substitution and beta conversion in the constructor interpretation.
A raw conversion may pass through ill-kinded intermediate constructors.
Parallel reduction from each well-kinded endpoint reaches a common reduct
and keeps its kind at every step. -/
namespace FrontierResearch.Lowering.OmegaConstructorSound
open Problem5 Problem5.Omega ConversionCore LocalKinding OmegaConstructorModel

variable {C : Type} {M : Model C}

/-- Every constructor in the substitution has its declared kind. -/
abbrev SubKinds (d e : List Kind) (s : Nat → Ty) :=
  ∀ {i k}, d[i]? = some k → HasKind e (s i) k

/-- The two semantic environments agree on every substituted variable. -/
abbrev Agrees {d e : List Kind} {s : Nat → Ty} (M : Model C)
    (ks : SubKinds d e s) (ρ : KEnv C d) (σ : KEnv C e) :=
  ∀ {i k} (hi : d[i]? = some k), interp_of_kind M σ (ks hi) = lookup ρ hi

private theorem raised_kind (ks : SubKinds d e s) : SubKinds (q :: d) (q :: e) (liftSub s) := by
  intro i k hi
  cases i with
  | zero => exact .var hi
  | succ i => exact ProducersSyntax.omega_rename (ks hi) (fun h => h)

theorem interp_shift (hk : HasKind d a k) (ρ : KEnv C d) (x : Sem C q) :
    interp_of_kind M (.cons x ρ) (ProducersSyntax.omega_rename hk (r := Nat.succ) (fun h => h)) =
      interp_of_kind M ρ hk :=
  interp_rename (M := M) hk Nat.succ ρ (.cons x ρ) (fun h => h) (fun hi => lookup_succ hi x)

private theorem raised_agrees {ks : SubKinds d e s} {ρ : KEnv C d} {σ : KEnv C e}
    (ag : Agrees M ks ρ σ) (x : Sem C q) :
    Agrees M (raised_kind ks) (.cons x ρ) (.cons x σ) := by
  intro i k hi
  cases i with
  | zero =>
    have eq : q = k := Option.some.inj hi
    subst k
    exact (interp_var (M := M) (.cons x σ) (i := 0) rfl).trans (lookup_zero x ρ).symm
  | succ i =>
    have old : d[i]? = some k := hi
    exact (interp_shift (M := M) (ks old) σ x).trans ((ag old).trans (lookup_succ old x).symm)

private theorem same_app {q j : Kind} {f g : Sem C (.arr q j)} {a b : Sem C q}
    (h : f = g) (v : a = b) : f a = g b := by cases h; cases v; rfl

private theorem same_arrow (M : Model C) {a b c e : C} (l : a = c) (r : b = e) :
    M.arrow a b = M.arrow c e := by cases l; cases r; rfl

/-- Substituting constructors is semantic environment substitution, at every kind. -/
theorem interp_subst (h : HasKind d t k) (ks : SubKinds d e s)
    (ρ : KEnv C d) (σ : KEnv C e) (ag : Agrees M ks ρ σ) :
    interp_of_kind M σ (kind_subst h ks) = interp_of_kind M ρ h := by
  induction h generalizing e s with
  | var hi => exact (ag hi).trans (interp_var (M := M) ρ hi).symm
  | arr ha hb ia ib =>
    exact (interp_arr (M := M) σ (kind_subst ha ks) (kind_subst hb ks)).trans
      ((same_arrow M (ia ks ρ σ ag) (ib ks ρ σ ag)).trans (interp_arr (M := M) ρ ha hb).symm)
  | all hb ih =>
    exact (interp_all (M := M) σ (kind_subst hb (raised_kind ks))).trans
      ((congrArg (M.all _) (funext (fun x => ih (raised_kind ks) (.cons x ρ) (.cons x σ)
        (raised_agrees (ks := ks) ag x)))).trans (interp_all (M := M) ρ hb).symm)
  | abs hb ih =>
    exact (interp_abs (M := M) σ (kind_subst hb (raised_kind ks))).trans
      ((funext (fun x => ih (raised_kind ks) (.cons x ρ) (.cons x σ)
        (raised_agrees (ks := ks) ag x))).trans (interp_abs (M := M) ρ hb).symm)
  | app hf ha ihf iha =>
    exact (interp_app (M := M) σ (kind_subst hf ks) (kind_subst ha ks)).trans
      ((same_app (ihf ks ρ σ ag) (iha ks ρ σ ag)).trans (interp_app (M := M) ρ hf ha).symm)

theorem interp_instantiate (hb : HasKind (q :: d) b k) (ha : HasKind d a q) (ρ : KEnv C d) :
    interp_of_kind M ρ (kind_inst hb ha) = interp_of_kind M (.cons (interp_of_kind M ρ ha) ρ) hb := by
  let plug : Nat → Ty := fun | 0 => a | i+1 => .var i
  have kinds : SubKinds (q :: d) d plug := by
    intro i k hk
    cases i with
    | zero => exact (Option.some.inj hk : q = k) ▸ ha
    | succ i => exact .var hk
  apply interp_subst hb kinds (.cons (interp_of_kind M ρ ha) ρ) ρ
  intro i k hk
  cases i with
  | zero => cases (Option.some.inj hk : q = k); rfl
  | succ i => exact (interp_var (M := M) ρ (i := i) hk).trans (lookup_succ (ρ := ρ) hk _).symm

private theorem interp_par (p : Par a b) (h : HasKind d a k) (ρ : KEnv C d) :
    interp_of_kind M ρ h = interp_of_kind M ρ (par_kind p h) := by
  induction p generalizing d k with
  | var => rfl
  | arr l r il ir =>
    cases h with
    | arr ha hb =>
      exact (interp_arr (M := M) ρ ha hb).trans ((same_arrow M (il ha ρ) (ir hb ρ)).trans
        (interp_arr (M := M) ρ (par_kind l ha) (par_kind r hb)).symm)
  | all p ih =>
    cases h with
    | all hb =>
      exact (interp_all (M := M) ρ hb).trans ((congrArg (M.all _) (funext fun x => ih hb (.cons x ρ))).trans
        (interp_all (M := M) ρ (par_kind p hb)).symm)
  | abs p ih =>
    cases h with
    | abs hb =>
      exact (interp_abs (M := M) ρ hb).trans ((funext fun x => ih hb (.cons x ρ)).trans
        (interp_abs (M := M) ρ (par_kind p hb)).symm)
  | app l r il ir =>
    cases h with
    | app hf ha =>
      exact (interp_app (M := M) ρ hf ha).trans ((same_app (il hf ρ) (ir ha ρ)).trans
        (interp_app (M := M) ρ (par_kind l hf) (par_kind r ha)).symm)
  | beta l r il ir =>
    cases h with
    | app hf ha =>
      cases hf with
      | abs hb =>
        have body := par_kind l hb
        have arg := par_kind r ha
        exact (interp_app (M := M) ρ (.abs hb) ha).trans
          ((same_app ((interp_abs (M := M) ρ hb).trans (funext (fun x => il hb (.cons x ρ)))) (ir ha ρ)).trans
            (interp_instantiate (M := M) body arg ρ).symm)

private theorem along (s : Star a b) (h : HasKind d a k) (ρ : KEnv C d) :
    ∃ endKind : HasKind d b k, interp_of_kind M ρ h = interp_of_kind M ρ endKind := by
  induction s with
  | refl => exact ⟨h,rfl⟩
  | tail _ red ih =>
    obtain ⟨mid,eq⟩ := ih
    exact ⟨par_kind red mid,eq.trans (interp_par red mid ρ)⟩

/-- Every raw constructor conversion agrees in the model at well-kinded endpoints. -/
theorem interp_conv (ht : HasKind d t q) (hu : HasKind d u q) (cv : Conv t u) (ρ : KEnv C d) :
    interp_of_kind M ρ ht = interp_of_kind M ρ hu := by
  obtain ⟨v,left,right⟩ := convJoin cv
  obtain ⟨_,l⟩ := along (M := M) left ht ρ
  obtain ⟨_,r⟩ := along (M := M) right hu ρ
  exact l.trans r.symm

end FrontierResearch.Lowering.OmegaConstructorSound
