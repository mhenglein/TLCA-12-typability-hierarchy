import FrontierResearch.Lowering.ProducersReadback
import FrontierResearch.Lowering.OmegaTrace

/-! Well-kinded source normal forms. These lemmas let us read types from
an actual Fω proof even when it contains constructor conversion. -/
namespace FrontierResearch.Lowering.LocalKinding

open Problem5 Problem5.Omega ConversionCore ConversionNormal ConversionKeys
open ProducersSyntax (omega_rename)

theorem kind_subst (h : HasKind d t k) {s : Nat → Ty}
    (env : ∀ {i j}, d[i]? = some j → HasKind e (s i) j) :
    HasKind e (t.subst s) k := by
  have lift {d e : List Kind} {s : Nat → Ty} {q : Kind}
      (v : ∀ {i j}, d[i]? = some j → HasKind e (s i) j) :
      ∀ {i j}, (q :: d)[i]? = some j → HasKind (q :: e) (liftSub s i) j := by
    intro i j hi
    cases i with
    | zero => exact .var hi
    | succ i => exact omega_rename (v hi) (fun {_ _} hv => hv)
  induction h generalizing e s with
  | var hv => exact env hv
  | arr _ _ ia ib => exact .arr (ia env) (ib env)
  | all _ ih => exact .all (ih (lift env))
  | abs _ ih => exact .abs (ih (lift env))
  | app _ _ ih ia => exact .app (ih env) (ia env)

theorem kind_inst (hb : HasKind (q :: d) b k) (ha : HasKind d a q) :
    HasKind d (instantiate b a) k := by
  apply kind_subst hb
  intro i j hi
  cases i with
  | zero => exact (Option.some.inj hi : q = j) ▸ ha
  | succ i => exact .var hi

theorem inst_congr {b b' a a' : Ty} (cb : Conv b b') (ca : Conv a a') :
    Conv (instantiate b a) (instantiate b' a') :=
  (Conv.beta (k := .star)).sym.trans ((Conv.app (.abs cb) ca).trans .beta)

theorem proper (h : HasType d g m a) : HasKind d a .star := by
  induction h with
  | var _ hk => exact hk
  | lam ha _ ih => exact .arr ha ih
  | app _ _ ih _ => cases ih with | arr _ hb => exact hb
  | gen _ ih => exact .all ih
  | inst _ ha ih => cases ih with | all hb => exact kind_inst hb ha
  | conv _ _ hb _ => exact hb

theorem par_kind (r : Par t u) (h : HasKind d t k) : HasKind d u k := by
  induction r generalizing d k with
  | var => exact h
  | arr _ _ ia ib => cases h with | arr ha hb => exact .arr (ia ha) (ib hb)
  | all _ ih => cases h with | all hb => exact .all (ih hb)
  | abs _ ih => cases h with | abs hb => exact .abs (ih hb)
  | app _ _ ih ia => cases h with | app hf ha => exact .app (ih hf) (ia ha)
  | beta _ _ ib ia =>
    cases h with
    | app hf ha => cases hf with | abs hb => exact kind_inst (ib hb) (ia ha)

theorem key_kind (h : HasKind d t k) : HasKind d (key h).val k := by
  obtain ⟨v, ht, hn⟩ := convJoin (key h).property.2
  rw [← normalStarEq (key h).property.1 hn]
  clear hn
  induction ht with
  | refl => exact h
  | tail _ p ih => exact par_kind p ih

theorem key_of_normal (h : HasKind d t k) (hn : BetaNormal u) (c : Conv t u) :
    (key h).val = u := by
  obtain ⟨z, l, r⟩ := convJoin ((key h).property.2.sym.trans c)
  exact (normalStarEq (key h).property.1 l).symm.trans (normalStarEq hn r)

theorem key_arr (ha : HasKind d a .star) (hb : HasKind d b .star) :
    (key (.arr ha hb)).val = .arr (key ha).val (key hb).val :=
  key_of_normal _ (.arr (key ha).property.1 (key hb).property.1)
    (.arr (key ha).property.2 (key hb).property.2)

theorem key_all (h : HasKind (q :: d) b .star) :
    (key (.all h)).val = .all q (key h).val :=
  key_of_normal _ (.all (key h).property.1) (.all (key h).property.2)

end FrontierResearch.Lowering.LocalKinding
