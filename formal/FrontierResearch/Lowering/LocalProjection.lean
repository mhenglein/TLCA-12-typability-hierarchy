import FrontierResearch.Lowering.LocalKinding

/-! Project each source type independently. Keep constructor applications with
proper arguments, including g X under ordinary quantification. A higher
argument position is dropped. Its result can have any first-order kind. -/
namespace FrontierResearch.Lowering.LocalProjection

open Problem5 Problem5.Omega ConversionCore ConversionNormal ConversionKeys
open ProducersReadback (infer infer_iff)
open ProducersSyntax (omega_rename)
open LocalKinding

def cut : Kind → Kind
  | .star => .star
  | .arr .star k => .arr .star (cut k)
  | .arr (.arr _ _) k => cut k

instance cutFirst (k : Kind) : F1.FirstKind (cut k) := by
  induction k with
  | star => exact F1.firstKind_star
  | arr j k _ ih => cases j <;> dsimp [cut] <;> infer_instance

/-- A closed filler, used only when projecting a constructor abstraction whose
argument position disappears. -/
def filler : Kind → Ty
  | .star => .all .star (.arr (.var 0) (.var 0))
  | .arr .star k => .abs .star (filler k)
  | .arr (.arr _ _) k => filler k

theorem filler_kind (k : Kind) : F1.HasKind d (filler k) (cut k) := by
  induction k generalizing d with
  | star => exact .all (.arr (.var rfl) (.var rfl))
  | arr j k _ ih =>
    cases j with
    | star => exact .abs ih
    | arr => exact ih

private theorem filler_rename (k : Kind) (r : Nat → Nat) : (filler k).rename r = filler k := by
  rw [← substVarRename]
  exact Shared.closed_sub (filler_kind (d := []) k) _

def raw (d : List Kind) : Ty → Ty
  | .var i => .var i
  | .arr a b => .arr (raw d a) (raw d b)
  | .all q b => .all (cut q) (raw (q :: d) b)
  | .abs .star b => .abs .star (raw (.star :: d) b)
  | .abs (.arr u v) b => instantiate (raw (.arr u v :: d) b) (filler (.arr u v))
  | .app f a => match infer d f with
    | some (.arr .star _) => .app (raw d f) (raw d a)
    | _ => raw d f

theorem raw_kind (h : HasKind d t k) : F1.HasKind (d.map cut) (raw d t) (cut k) := by
  induction h with
  | var hv => exact .var (by simp [List.getElem?_map, hv])
  | arr _ _ ia ib => exact .arr ia ib
  | all _ ih => exact .all ih
  | @abs j d b k _ ih =>
    cases j with
    | star => exact .abs ih
    | arr u v => exact F1.Boundary.kind_instantiate ih (filler_kind (.arr u v))
  | @app d f j k a hf _ ih ia =>
    cases j with
    | star => simpa only [raw, infer_iff.mpr hf] using (F1.HasKind.app ih ia)
    | arr u v => simpa only [raw, infer_iff.mpr hf, cut] using ih

private theorem lift_env {d e : List Kind} {r : Nat → Nat} {q : Kind}
    (env : ∀ {i j}, d[i]? = some j → e[r i]? = some j) :
    ∀ {i j}, (q :: d)[i]? = some j → (q :: e)[upRen r i]? = some j := by
  intro i j hi
  cases i with
  | zero => exact hi
  | succ i => exact env hi

theorem raw_rename (h : HasKind d t k) {r : Nat → Nat}
    (env : ∀ {i j}, d[i]? = some j → e[r i]? = some j) :
    raw e (t.rename r) = (raw d t).rename r := by
  induction h generalizing e r with
  | var => rfl
  | arr _ _ ia ib => simp only [Ty.rename, raw, ia env, ib env]
  | all _ ih => simp only [Ty.rename, raw, ih (lift_env env)]
  | @abs j d b k _ ih =>
    cases j with
    | star => simp only [Ty.rename, raw, ih (lift_env env)]
    | arr u v => simp only [Ty.rename, raw, ih (lift_env env), instRename, filler_rename]
  | @app d f j k a hf _ ih ia =>
    have renamed := infer_iff.mpr (omega_rename hf env)
    cases j <;> simp only [Ty.rename, raw, infer_iff.mpr hf, renamed, ih env, ia env]

/-- Decode a well-kinded source type by first eliminating its β-redexes. -/
def project (h : HasKind d t k) : Ty := raw d (key h).val

theorem project_kind (h : HasKind d t k) : F1.HasKind (d.map cut) (project h) (cut k) :=
  raw_kind (key_kind h)

theorem project_conv (ha : HasKind d a k) (hb : HasKind d b j) (c : Conv a b) :
    project ha = project hb := congrArg (raw d) ((key_eq_iff ha hb).mpr c)

theorem project_arr (ha : HasKind d a .star) (hb : HasKind d b .star) :
    project (.arr ha hb) = .arr (project ha) (project hb) := by
  unfold project
  rw [key_arr ha hb]
  rfl

theorem project_all (h : HasKind (q :: d) b .star) :
    project (.all h) = .all (cut q) (project h) := by
  unfold project
  rw [key_all h]
  rfl

theorem project_rename (h : HasKind d t k) {r : Nat → Nat}
    (env : ∀ {i j}, d[i]? = some j → e[r i]? = some j) :
    project (omega_rename h env) = (project h).rename r := by
  unfold project
  rw [key_of_normal _ (normalRename (key h).property.1 r) (convRename (key h).property.2 r)]
  exact raw_rename (key_kind h) env

end FrontierResearch.Lowering.LocalProjection
