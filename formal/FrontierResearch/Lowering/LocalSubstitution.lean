import FrontierResearch.Lowering.LocalProjection

/-! Projection before normalization commutes with a well-kinded substitution.
Also, substituting a normal proper type into a normal body preserves normality:
a variable of proper kind cannot be the function of a constructor application. -/
namespace FrontierResearch.Lowering.LocalSubstitution

open Problem5 Problem5.Omega LocalKinding LocalProjection ConversionCore ConversionNormal
open ProducersSyntax (omega_rename)
open FiniteClients (oneSub)

abbrev Valid (d e : List Kind) (s : Nat → Ty) := ∀ {i j}, d[i]? = some j → HasKind e (s i) j

theorem lift_valid {s : Nat → Ty} (vs : Valid d e s) : Valid (q :: d) (q :: e) (liftSub s) := by
  intro i j hi
  cases i with
  | zero => exact .var hi
  | succ i => exact omega_rename (vs hi) (fun {_ _} hv => hv)

theorem single_valid (ha : HasKind d a q) : Valid (q :: d) d (oneSub a) := by
  intro i j hi
  cases i with
  | zero => exact (Option.some.inj hi : q = j) ▸ ha
  | succ i => exact .var hi

theorem raw_sub (h : HasKind d t k) (hs : Valid d e s)
    (eq : ∀ {i j}, d[i]? = some j → raw e (s i) = v i) :
    raw e (t.subst s) = (raw d t).subst v := by
  have liftEq {d e : List Kind} {s v : Nat → Ty} {q : Kind} (hs : Valid d e s)
      (eq : ∀ {i j}, d[i]? = some j → raw e (s i) = v i) :
      ∀ {i j}, (q :: d)[i]? = some j → raw (q :: e) (liftSub s i) = liftSub v i := by
    intro i j hi
    cases i with
    | zero => rfl
    | succ i =>
      change raw (q :: e) ((s i).rename Nat.succ) = (v i).rename Nat.succ
      rw [raw_rename (hs hi) (e := q :: e) (r := Nat.succ) (fun {_ _} hv => hv), eq hi]
  induction h generalizing e s v with
  | var hv => exact eq hv
  | arr _ _ ia ib => simp only [Ty.subst, raw, ia hs eq, ib hs eq]
  | all _ ih => simp only [Ty.subst, raw, ih (lift_valid hs) (liftEq hs eq)]
  | @abs j d b k _ ih =>
    cases j with
    | star => simp only [Ty.subst, raw, ih (lift_valid hs) (liftEq hs eq)]
    | arr u w =>
      simp only [Ty.subst, raw, ih (lift_valid hs) (liftEq hs eq), instSub,
        Shared.closed_sub (filler_kind (d := []) (.arr u w))]
  | @app d f j k a hf _ ih ia =>
    have afterSub := ProducersReadback.infer_iff.mpr (kind_subst hf hs)
    cases j <;> simp only [Ty.subst, raw, ProducersReadback.infer_iff.mpr hf, afterSub, ih hs eq, ia hs eq]

theorem raw_inst (hb : HasKind (q :: d) b k) (ha : HasKind d a q) :
    raw d (instantiate b a) = instantiate (raw (q :: d) b) (raw d a) := by
  apply raw_sub hb (single_valid ha) (v := oneSub (raw d a))
  intro i j _
  cases i <;> rfl

abbrev NotAbs (t : Ty) := ∀ j b, t ≠ .abs j b

theorem notAbs_rename (t : Ty) (h : NotAbs t) (r : Nat → Nat) :
    NotAbs (t.rename r) := by
  cases t <;> intro j b eq <;> cases eq
  exact h _ _ rfl

private theorem head_sub (hf : HasKind d f (.arr j k)) (nf : NotAbs f)
    (hs : ∀ {i j}, d[i]? = some j → j ≠ .star → NotAbs (s i)) : NotAbs (f.subst s) := by
  cases hf with
  | var hi => exact hs hi (by intro h; cases h)
  | app => intro j b eq; cases eq
  | abs => exact False.elim (nf _ _ rfl)

private theorem normal_sub (hn : BetaNormal t) (hk : HasKind d t k)
    (hs : ∀ {i j}, d[i]? = some j → BetaNormal (s i) ∧ (j ≠ .star → NotAbs (s i))) :
    BetaNormal (t.subst s) := by
  have lift {d : List Kind} {q : Kind} {s : Nat → Ty}
      (hs : ∀ {i j}, d[i]? = some j → BetaNormal (s i) ∧ (j ≠ .star → NotAbs (s i))) :
      ∀ {i j}, (q :: d)[i]? = some j →
        BetaNormal (liftSub s i) ∧ (j ≠ .star → NotAbs (liftSub s i)) := by
    intro i j hi
    cases i with
    | zero => exact ⟨.var, fun _ _ _ h => by cases h⟩
    | succ i =>
      have v := hs hi
      exact ⟨normalRename v.1 _, fun ne => notAbs_rename _ (v.2 ne) _⟩
  induction hn generalizing d k s with
  | var => cases hk with | var hi => exact (hs hi).1
  | arr _ _ ia ib => cases hk with | arr ha hb => exact .arr (ia ha hs) (ib hb hs)
  | abs _ ih => cases hk with | abs hb => exact .abs (ih hb (lift hs))
  | all _ ih => cases hk with | all hb => exact .all (ih hb (lift hs))
  | app _ _ nF ih ia =>
    cases hk with
    | app hf ha => exact .app (ih hf hs) (ia ha hs) (head_sub hf nF (fun h => (hs h).2))

theorem proper_inst_normal (hb : HasKind (.star :: d) b k) (nb : BetaNormal b) (na : BetaNormal a) :
    BetaNormal (instantiate b a) := by
  apply normal_sub nb hb (s := oneSub a)
  intro i j hi
  cases i with
  | zero => exact ⟨na, fun ne => False.elim (ne (Option.some.inj hi).symm)⟩
  | succ i => exact ⟨.var, fun _ _ _ h => by cases h⟩

theorem proper_project_inst (hb : HasKind (.star :: d) b k) (ha : HasKind d a .star) :
    project (kind_inst hb ha) = instantiate (project hb) (project ha) := by
  unfold project
  let nb := key_kind hb
  let na := key_kind ha
  rw [key_of_normal _ (proper_inst_normal nb (ConversionKeys.key hb).property.1 (ConversionKeys.key ha).property.1)
    (LocalKinding.inst_congr (ConversionKeys.key hb).property.2 (ConversionKeys.key ha).property.2)]
  exact raw_inst nb na

end FrontierResearch.Lowering.LocalSubstitution
