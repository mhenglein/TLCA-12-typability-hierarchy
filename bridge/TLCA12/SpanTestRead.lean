import TLCA12.SpanTestPrefix

/-! Read a quantified prefix at any substitution that acts as the
given renaming on the older variables. -/
namespace TLCA12.Offset.SpanTest
open FomegaCollapse Scheme Network PairShape

variable {P Q K W : List Kind} {r : Nat} {i : Kind}
  {X V E : Type} {G : Diagram V E X} {p : V → Option Tm} {s t : KSub K K}
  {A : V → Con K .star} {B : E → Con K .star}

variable {Γ : OCtx W} {m : Tm}

theorem read {T : Con (Q ++ P) .star} {d : KRen P W} (ok : Bounded r Q)
    (a : Ranked r Γ m ((bind P Q T).ren d))
    (u : KSub (Q ++ P) W) (fu : KSub.Fits r u)
    (keep : ∀ ⦃j⦄ (x : KVar P j), u (outer P Q x) = .var (d x)) :
    Ranked r Γ m (T.sub u) := by
  induction Q with
  | nil =>
    have eq : d.toSub = u := by
      funext j x
      exact (keep x).symm
    change Ranked r Γ m (T.ren d) at a
    rwa [Con.ren_eq_sub,eq] at a
  | cons j Q ih =>
    let v : KSub (Q ++ P) W := fun ⦃_⦄ x => u (.old x)
    have h := ih (T := .all j T) (fun k e => ok k (List.mem_cons_of_mem _ e))
      a v (fun ⦃_⦄ x e => fu (.old x) e) (fun ⦃_⦄ x => keep x)
    have use := Ranked.inst (u .top) h (fu .top (ok _ List.mem_cons_self))
    change Ranked r Γ m ((T.sub (v.lift j)).openAt (u .top)) at use
    have eq : (T.sub (v.lift j)).openAt (u .top) = T.sub u := by
      rw [Con.openAt,Con.sub_sub]
      congr 1
      funext i x
      cases x with
      | top => rfl
      | old y => exact Con.open_wk (v y) (u .top)
    rwa [eq] at use

def Fixes (P Q : List Kind) (u : KSub (Q ++ P) (Q ++ P)) :=
  ∀ ⦃j⦄ (x : KVar P j), u (outer P Q x) = .var (outer P Q x)

theorem atPosition {Γ : OCtx P} {T : Con (Q ++ P) .star}
    (ok : Bounded r Q) (h : T.Fits r) {j : Nat}
    (pos : Γ[j]? = some (bind P Q T))
    {u : KSub (Q ++ P) (Q ++ P)} (fu : KSub.Fits r u) (keep : Fixes P Q u) :
    Ranked r (Γ.map (Con.ren (outer P Q))) (.var j) (T.sub u) :=
  read ok (.var (by simp [pos]) ((fit ok h).ren _)) u fu keep

theorem atSelf {Γ : OCtx P} {T : Con (Q ++ P) .star}
    (ok : Bounded r Q) (h : T.Fits r) {j : Nat}
    (pos : Γ[j]? = some (bind P Q T)) :
    Ranked r (Γ.map (Con.ren (outer P Q))) (.var j) T := by
  have a := atPosition ok h pos (u := KSub.identity)
    (fun ⦃_⦄ _ hi => hi) (fun ⦃_⦄ _ => rfl)
  rwa [Con.sub_id] at a

end TLCA12.Offset.SpanTest
