import TLCA12.PairSplitEnds

/-! Quantify only the newer parameters. The older parameters stay
available for a common receiving substitution. -/
namespace TLCA12.Offset.SpanTest
open FomegaCollapse Scheme Network PairShape

variable {P Q K W : List Kind} {r : Nat} {i : Kind}
  {X V E : Type} {G : Diagram V E X} {p : V → Option Tm} {s t : KSub K K}
  {A : V → Con K .star} {B : E → Con K .star}

def outer (P : List Kind) : (Q : List Kind) → KRen P (Q ++ P)
  | [] => fun ⦃_⦄ x => x
  | _::Q => fun ⦃_⦄ x => .old (outer P Q x)

def extend (u : KSub P W) : (Q : List Kind) → KSub (Q ++ P) (Q ++ W)
  | [] => u
  | i::Q => (extend u Q).lift i

def bind (P : List Kind) : (Q : List Kind) → Con (Q ++ P) .star → Con P .star
  | [],T => T
  | i::Q,T => bind P Q (.all i T)

theorem fit {T : Con (Q ++ P) .star} (ok : Bounded r Q) (h : T.Fits r) :
    (bind P Q T).Fits r := by
  induction Q with
  | nil => exact h
  | cons i Q ih =>
    exact ih (T := .all i T) (fun k hk => ok k (List.mem_cons_of_mem _ hk))
      ⟨ok i List.mem_cons_self,h⟩

theorem extendFits {u : KSub P W} (h : KSub.Fits r u) (Q : List Kind) :
    KSub.Fits r (extend u Q) := by
  induction Q with
  | nil => exact h
  | cons i Q ih => exact ih.lift i

theorem subst (u : KSub P W) (T : Con (Q ++ P) .star) :
    (bind P Q T).sub u = bind W Q (T.sub (extend u Q)) := by
  induction Q with
  | nil => rfl
  | cons i Q ih => exact ih (.all i T)

theorem introAll {Γ : OCtx P} {m : Tm} {T : Con (Q ++ P) .star}
    (ok : Bounded r Q) (h : Ranked r (Γ.map (Con.ren (outer P Q))) m T) :
    Ranked r Γ m (bind P Q T) := by
  induction Q with
  | nil =>
    have id : @Con.ren P P .star (outer P []) = _root_.id := by
      funext Z
      rw [Con.ren_eq_sub]
      exact Z.sub_id
    rwa [id,List.map_id] at h
  | cons i Q ih =>
    apply ih (T := .all i T) (fun k hk => ok k (List.mem_cons_of_mem _ hk))
    apply Ranked.gen _ (ok _ List.mem_cons_self)
    simp only [OCtx.wk,List.map_map,Function.comp_def,Con.ren_ren]
    exact h

end TLCA12.Offset.SpanTest
