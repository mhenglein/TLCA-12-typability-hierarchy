import FrontierResearch.Lowering.ConversionCore
import FrontierResearch.Lowering.LocalKinding
import FrontierResearch.Lowering.ProducersReadback

/-! A fully kinded semantic model for Fω constructors.

The evaluator is indexed by the executable kind inference procedure. This is
important in Lean because the declarative kind judgment is a proposition and
cannot be eliminated directly into a semantic value. The theorem infer_iff
connects the index to the repository's declarative kind judgment.
-/

namespace FrontierResearch.Lowering.OmegaConstructorModel

open FrontierResearch.Problem5 FrontierResearch.Problem5.Omega
open FrontierResearch.Lowering.ConversionCore
open FrontierResearch.Lowering.ProducersReadback

/- Semantic values for a constructor kind. Proper values are supplied by C;
higher kinds are function spaces. -/
def Sem (C : Type) : Kind → Type
  | .star => C
  | .arr k j => Sem C k → Sem C j

structure Model (C : Type) where
  arrow : C → C → C
  all : ∀ q, (Sem C q → C) → C
  default : ∀ q, Sem C q

/- A de Bruijn environment indexed by the kinds of its entries. -/
inductive KEnv (C : Type) : List Kind → Type where
  | nil : KEnv C []
  | cons {q : Kind} {d : List Kind} : Sem C q → KEnv C d → KEnv C (q :: d)

def lookup (ρ : KEnv C d) : {i : Nat} → {q : Kind} → d[i]? = some q → Sem C q
  | 0, _, h => by
      cases ρ with
      | cons x _ =>
          cases h
          exact x
      | nil => simp at h
  | i+1, _, h => by
      cases ρ with
      | cons _ ρ => exact lookup ρ (i := i) h
      | nil => simp at h

def defaultEnv (M : Model C) : (d : List Kind) → KEnv C d
  | [] => .nil
  | q :: d => .cons (M.default q) (defaultEnv M d)

private theorem infer_kind {d : List Kind} {t : Ty} {q : Kind}
    (h : HasKind d t q) : infer d t = some q :=
  (infer_iff).mpr h

theorem hasKind_unique {d : List Kind} {t : Ty} {q q' : Kind}
    (h : HasKind d t q) (h' : HasKind d t q') : q = q' :=
  Option.some.inj ((infer_kind h).symm.trans (infer_kind h'))

/- Interpret a well-kinded constructor. The final equality argument is the
executable kind certificate, which makes this definition computational. -/
def interp (M : Model C) (ρ : KEnv C d) (q : Kind) (t : Ty)
    (h : infer d t = some q) : Sem C q :=
  match t with
  | .var i => lookup ρ h
  | .arr a b =>
      let ha : infer d a = some .star := by
        by_cases hc : infer d a = some .star ∧ infer d b = some .star
        · exact hc.1
        · simp [infer, hc] at h
      let hb : infer d b = some .star := by
        by_cases hc : infer d a = some .star ∧ infer d b = some .star
        · exact hc.2
        · simp [infer, hc] at h
      have hq : q = .star := by
        by_cases hc : infer d a = some .star ∧ infer d b = some .star
        · exact (Option.some.inj (by simpa [infer, hc] using h)).symm
        · simp [infer, hc] at h
      hq ▸ M.arrow (interp M ρ .star a ha) (interp M ρ .star b hb)
  | .all k b =>
      let hb : infer (k :: d) b = some .star := by
        by_cases hc : infer (k :: d) b = some .star
        · exact hc
        · simp [infer, hc] at h
      have hq : q = .star := by
        exact (Option.some.inj (by simpa [infer, hb] using h)).symm
      hq ▸ M.all k (fun x => interp M (.cons x ρ) .star b hb)
  | .abs k b =>
      match hb : infer (k :: d) b with
      | none => by simp [infer, hb] at h
      | some j =>
          have hq : .arr k j = q := Option.some.inj (by simpa [infer, hb] using h)
          hq ▸ (fun x => interp M (.cons x ρ) j b hb)
  | .app f a =>
      match hf : infer d f with
      | none => by simp [infer, hf] at h
      | some .star => by simp [infer, hf] at h
      | some (.arr k j) =>
          let ha : infer d a = some k := by
            by_cases hc : infer d a = some k
            · exact hc
            · simp [infer, hf, hc] at h
          have hq : j = q := Option.some.inj (by simpa [infer, hf, ha] using h)
          hq ▸ (interp M ρ (.arr k j) f hf) (interp M ρ k a ha)
termination_by t

def interp_of_kind (M : Model C) (ρ : KEnv C d)
    (h : HasKind d t q) : Sem C q :=
  interp M ρ q t (infer_kind h)

theorem interp_var {d : List Kind} {i : Nat} {q : Kind}
    (ρ : KEnv C d) (h : d[i]? = some q) :
    interp_of_kind M ρ (.var h) = lookup ρ h := by
  simp [interp_of_kind, interp]

theorem interp_arr {d : List Kind} {a b : Ty}
    (ρ : KEnv C d) (ha : HasKind d a .star) (hb : HasKind d b .star) :
    interp_of_kind M ρ (.arr ha hb) =
      M.arrow (interp_of_kind M ρ ha) (interp_of_kind M ρ hb) := by
  simp [interp_of_kind, interp]
  rfl

theorem interp_all {d : List Kind} {q : Kind} {b : Ty}
    (ρ : KEnv C d) (h : HasKind (q :: d) b .star) :
    interp_of_kind M ρ (.all h) =
      M.all q (fun x => interp_of_kind M (.cons x ρ) h) := by
  simp [interp_of_kind, interp]
  rfl

theorem interp_abs {d : List Kind} {q j : Kind} {b : Ty}
    (ρ : KEnv C d) (h : HasKind (q :: d) b j) :
    interp_of_kind M ρ (.abs h) =
      (fun x => interp_of_kind M (.cons x ρ) h) := by
  have hk := infer_kind h
  unfold interp_of_kind
  rw [interp]
  split <;> simp_all <;> subst_vars <;> rfl

theorem interp_app {d : List Kind} {f a : Ty} {q j : Kind}
    (ρ : KEnv C d) (hf : HasKind d f (.arr q j)) (ha : HasKind d a q) :
    interp_of_kind M ρ (.app hf ha) =
      interp_of_kind M ρ hf (interp_of_kind M ρ ha) := by
  have hkf := infer_kind hf
  have hka := infer_kind ha
  unfold interp_of_kind
  rw [interp]
  split <;> simp_all
  all_goals
    rcases hkf with ⟨rfl, rfl⟩
    rfl

theorem lookup_zero (x : Sem C q) (ρ : KEnv C d) :
    lookup (.cons x ρ) (i := 0) (q := q) rfl = x := by
  rfl

theorem lookup_succ {ρ : KEnv C d} {i : Nat} {q p : Kind}
    (h : d[i]? = some q) (x : Sem C p) :
    lookup (.cons x ρ) (i := i + 1) (q := q) (by simpa using h) = lookup ρ h := by
  cases i <;> rfl

private theorem lookup_extend
    {p : Kind} {d e : List Kind} {r : Nat → Nat}
    {ρ : KEnv C d} {σ : KEnv C e} (x : Sem C p)
    (hr : ∀ {i q}, d[i]? = some q → e[r i]? = some q)
    (hs : ∀ {i q} (hd : d[i]? = some q),
      lookup σ (hr hd) = lookup ρ hd)
    (hr' : ∀ {i q}, (p :: d)[i]? = some q →
      (p :: e)[upRen r i]? = some q) :
    ∀ {i q} (hi : (p :: d)[i]? = some q),
      lookup (.cons x σ) (hr' hi) = lookup (.cons x ρ) hi := by
  intro i q hi
  cases i with
  | zero => rfl
  | succ i =>
      have hdi : d[i]? = some q := by simpa using hi
      have htarget : e[r i]? = some q := hr hdi
      have htarget' : (p :: e)[upRen r (i + 1)]? = some q := hr' hi
      have htarget_eq : htarget' = (by simpa [upRen] using htarget) :=
        Subsingleton.elim _ _
      calc
        lookup (.cons x σ) (i := upRen r (i + 1)) (q := q) htarget' =
            lookup (.cons x σ) (i := r i + 1) (q := q)
              (by simpa [upRen] using htarget) := by
              exact congrArg (fun h => lookup (.cons x σ) h) htarget_eq
        _ = lookup σ htarget := by
          simpa [upRen] using (lookup_succ (ρ := σ) htarget x)
        _ = lookup ρ hdi := hs hdi
        _ = lookup (.cons x ρ) (i := i + 1) (q := q) hi := by
          have hsource : (p :: d)[i + 1]? = some q := by simpa using hdi
          have hsource_eq : hi = hsource := Subsingleton.elim _ _
          rw [hsource_eq]
          symm
          simpa using (lookup_succ (ρ := ρ) hdi x)

private theorem interp_rename_kind
    {d e : List Kind} {t : Ty} {k : Kind}
    (h : HasKind d t k) (r : Nat → Nat) (h' : HasKind e (t.rename r) k)
    (ρ : KEnv C d) (σ : KEnv C e)
    (hr : ∀ {i q}, d[i]? = some q → e[r i]? = some q)
    (hs : ∀ {i q} (hd : d[i]? = some q),
      lookup σ (hr hd) = lookup ρ hd) :
    interp_of_kind M σ h' = interp_of_kind M ρ h := by
  induction h generalizing e r σ with
  | var hv =>
      cases h' with
      | var hv' =>
          have heq : hv' = hr hv := Subsingleton.elim _ _
          have eqv : interp_of_kind M σ (HasKind.var hv') =
              interp_of_kind M ρ (HasKind.var hv) := by
            calc
              interp_of_kind M σ (HasKind.var hv') = lookup σ hv' :=
                interp_var (M := M) σ hv'
              _ = lookup σ (hr hv) := by rw [heq]
              _ = lookup ρ hv := hs hv
              _ = interp_of_kind M ρ (HasKind.var hv) :=
                (interp_var (M := M) ρ hv).symm
          simpa only [Ty.rename] using eqv
  | arr ha hb iha ihb =>
      cases h' with
      | arr ha' hb' =>
          have eqarr : interp_of_kind M σ (.arr ha' hb') =
              interp_of_kind M ρ (.arr ha hb) := by
            have h1 : interp_of_kind M σ (.arr ha' hb') =
                M.arrow (interp_of_kind M σ ha') (interp_of_kind M σ hb') :=
              interp_arr (M := M) σ ha' hb'
            have h2 : M.arrow (interp_of_kind M σ ha') (interp_of_kind M σ hb') =
                M.arrow (interp_of_kind M ρ ha) (interp_of_kind M ρ hb) :=
              (congrArg (fun x => M.arrow x (interp_of_kind M σ hb'))
                (iha r ha' ρ σ hr hs)).trans
                (congrArg (M.arrow (interp_of_kind M ρ ha))
                  (ihb r hb' ρ σ hr hs))
            have h3 : M.arrow (interp_of_kind M ρ ha) (interp_of_kind M ρ hb) =
                interp_of_kind M ρ (.arr ha hb) :=
              (interp_arr (M := M) ρ ha hb).symm
            exact h1.trans (h2.trans h3)
          simpa only [Ty.rename] using eqarr
  | all hb ih =>
      cases h' with
      | all hb' =>
          have eqall : interp_of_kind M σ (.all hb') =
              interp_of_kind M ρ (.all hb) := by
            have h1 : interp_of_kind M σ (.all hb') =
                M.all _ (fun x => interp_of_kind M (.cons x σ) hb') :=
              interp_all (M := M) σ hb'
            have hfun :
                (fun x => interp_of_kind M (.cons x σ) hb') =
                (fun x => interp_of_kind M (.cons x ρ) hb) := by
              funext x
              exact ih (upRen r) hb' (.cons x ρ) (.cons x σ)
                (by
                  intro i j hi
                  cases i with
                  | zero => simpa [upRen] using hi
                  | succ i => simpa [upRen] using hr hi)
                (by
                  intro i j hi
                  exact lookup_extend x hr hs
                    (by
                      intro i j hi
                      cases i with
                      | zero => simpa [upRen] using hi
                      | succ i => simpa [upRen] using hr hi) hi)
            have h2 : M.all _ (fun x => interp_of_kind M (.cons x σ) hb') =
                M.all _ (fun x => interp_of_kind M (.cons x ρ) hb) :=
              congrArg (M.all _) hfun
            have h3 : M.all _ (fun x => interp_of_kind M (.cons x ρ) hb) =
                interp_of_kind M ρ (.all hb) :=
              (interp_all (M := M) ρ hb).symm
            exact h1.trans (h2.trans h3)
          simpa only [Ty.rename] using eqall
  | abs hb ih =>
      cases h' with
      | abs hb' =>
          have eqabs : interp_of_kind M σ (.abs hb') =
              interp_of_kind M ρ (.abs hb) := by
            have h1 : interp_of_kind M σ (.abs hb') =
                (fun x => interp_of_kind M (.cons x σ) hb') :=
              interp_abs (M := M) σ hb'
            have hfun :
                (fun x => interp_of_kind M (.cons x σ) hb') =
                (fun x => interp_of_kind M (.cons x ρ) hb) := by
              funext x
              exact ih (upRen r) hb' (.cons x ρ) (.cons x σ)
                (by
                  intro i j hi
                  cases i with
                  | zero => simpa [upRen] using hi
                  | succ i => simpa [upRen] using hr hi)
                (by
                  intro i j hi
                  exact lookup_extend x hr hs
                    (by
                      intro i j hi
                      cases i with
                      | zero => simpa [upRen] using hi
                      | succ i => simpa [upRen] using hr hi) hi)
            have h2 : (fun x => interp_of_kind M (.cons x σ) hb') =
                (fun x => interp_of_kind M (.cons x ρ) hb) := hfun
            have h3 : (fun x => interp_of_kind M (.cons x ρ) hb) =
                interp_of_kind M ρ (.abs hb) :=
              (interp_abs (M := M) ρ hb).symm
            exact h1.trans (h2.trans h3)
          simpa only [Ty.rename] using eqabs
  | app hf ha ihf iha =>
      cases h' with
      | app hf' ha' =>
          have hfRen : HasKind e (Ty.rename r _) _ :=
            ProducersSyntax.omega_rename hf hr
          have hkEq := hasKind_unique hf' hfRen
          cases hkEq
          have eqapp : interp_of_kind M σ (.app hf' ha') =
              interp_of_kind M ρ (.app hf ha) := by
            calc
              interp_of_kind M σ (.app hf' ha') =
                  interp_of_kind M σ hf' (interp_of_kind M σ ha') :=
                interp_app (M := M) σ hf' ha'
              _ = interp_of_kind M ρ hf (interp_of_kind M ρ ha) := by
                calc
                  interp_of_kind M σ hf' (interp_of_kind M σ ha') =
                      interp_of_kind M ρ hf (interp_of_kind M σ ha') :=
                    congrArg (fun f => f (interp_of_kind M σ ha'))
                      (ihf r hf' ρ σ hr hs)
                  _ = interp_of_kind M ρ hf (interp_of_kind M ρ ha) :=
                    congrArg (interp_of_kind M ρ hf)
                      (iha r ha' ρ σ hr hs)
              _ = interp_of_kind M ρ (.app hf ha) :=
                (interp_app (M := M) ρ hf ha).symm
          simpa only [Ty.rename] using eqapp

theorem interp_rename
    {d e : List Kind} {t : Ty} {k : Kind}
    (h : HasKind d t k) (r : Nat → Nat) (ρ : KEnv C d) (σ : KEnv C e)
    (hr : ∀ {i q}, d[i]? = some q → e[r i]? = some q)
    (hs : ∀ {i q} (hd : d[i]? = some q),
      lookup σ (hr hd) = lookup ρ hd) :
    interp_of_kind M σ (ProducersSyntax.omega_rename h hr) =
      interp_of_kind M ρ h :=
  interp_rename_kind h r (ProducersSyntax.omega_rename h hr) ρ σ hr hs
end FrontierResearch.Lowering.OmegaConstructorModel
