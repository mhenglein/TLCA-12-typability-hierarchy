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


/-- The semantic equations and conversion laws are packaged explicitly. This
interface lets a reducibility proof choose its semantic carrier while keeping
constructor substitution and beta conversion as named obligations. -/
structure LawfulModel (C : Type) (M : Model C) where
  interp_var : ∀ {d i q} (ρ : KEnv C d) (h : d[i]? = some q),
    interp M ρ q (.var i) (by simpa [infer] using h) = lookup ρ h
  interp_arr : ∀ {d a b} (ρ : KEnv C d)
    (ha : HasKind d a .star) (hb : HasKind d b .star),
    interp_of_kind M ρ (.arr ha hb) =
      M.arrow (interp_of_kind M ρ ha) (interp_of_kind M ρ hb)
  interp_all : ∀ {d q b} (ρ : KEnv C d)
    (h : HasKind (q :: d) b .star),
    interp_of_kind M ρ (.all h) =
      M.all q (fun x => interp_of_kind M (.cons x ρ) h)
  interp_abs : ∀ {d q b j} (ρ : KEnv C d)
    (h : HasKind (q :: d) b j),
    interp_of_kind M ρ (.abs h) =
      (fun x => interp_of_kind M (.cons x ρ) h)
  interp_app : ∀ {d f a q j} (ρ : KEnv C d)
    (hf : HasKind d f (.arr q j)) (ha : HasKind d a q),
    interp_of_kind M ρ (.app hf ha) =
      interp_of_kind M ρ hf (interp_of_kind M ρ ha)
  interp_subst : ∀ {d e t q} (h : HasKind d t q) (s : Nat → Ty)
    (hsk : ∀ {i q}, d[i]? = some q → HasKind e (s i) q)
    (ρ : KEnv C e) (σ : KEnv C d),
    (∀ {i q} (hi : d[i]? = some q),
      interp_of_kind M ρ (hsk hi) = lookup σ hi) →
    interp_of_kind M ρ (LocalKinding.kind_subst h hsk) =
      interp_of_kind M σ h
  interp_conv : ∀ {d t u q} (ht : HasKind d t q) (hu : HasKind d u q)
    (h : Conv t u) (ρ : KEnv C d),
    interp_of_kind M ρ ht = interp_of_kind M ρ hu

end FrontierResearch.Lowering.OmegaConstructorModel
