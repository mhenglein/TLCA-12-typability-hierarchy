import TLCA12.WalkNormalPair

/-! Church tuples with exact inversion at an arbitrary result type. -/
namespace TLCA12.Offset.Fold
open FomegaCollapse

variable {r : Nat} {K : List Kind} {Γ : OCtx K}

def tuple : List Tm → Tm
  | [] => unit
  | t :: ts => pair t (tuple ts)

theorem tuple_split {ts : List Tm} {A : Con K .star}
    (d : Ranked r Γ (tuple ts) A) :
    ∃ ps, Fields r Γ ts ps ∧ Ranked r ps (pack ts.length) A := by
  induction ts generalizing Γ A with
  | nil =>
    have d0 : Ranked r [] unit A := by
      apply Ranked.unrename (fun _ => Γ.length) d
      intro i T hi
      have none : Γ[Γ.length]? = none :=
        List.getElem?_eq_none (Nat.le_refl _)
      rw [none] at hi
      contradiction
    exact ⟨[],.nil,by simpa [tuple,pack] using d0⟩
  | cons t ts ih =>
    have d' : Ranked r Γ (pair t (tuple ts)) A := by
      simpa [tuple] using d
    obtain ⟨P,Q,head,tail,spine⟩ := pair_split d'
    obtain ⟨ps,fields,prod⟩ := ih tail
    have prod' : Ranked r (P :: ps) ((pack ts.length).ren Nat.succ) Q := by
      have shifted := prod.rename Nat.succ
        (Δ := P :: ps)
        (by
          intro i T hi
          simpa using hi)
      exact shifted
    have out : Ranked r (P :: ps)
        (pair (.var 0) ((pack ts.length).ren Nat.succ)) A := by
      have raw := spine.cut (Δ := P :: ps) (s := fun
        | 0 => .var 0
        | _+1 => (pack ts.length).ren Nat.succ)
        (by
          intro i T hi fit
          cases i with
          | zero =>
            have e : P = T := by simpa using hi
            subst T
            exact .var rfl fit
          | succ i =>
            cases i with
            | zero =>
              have e : Q = T := by simpa using hi
              exact e ▸ prod'
            | succ i => simp at hi)
      simpa [pair,pack,Tm.sub,Tm.lift,Tm.ren] using raw
    exact ⟨P :: ps,.cons head fields,by simpa [pack] using out⟩

theorem tuple_intro {ts : List Tm} {ps : OCtx K}
    (h : Fields r Γ ts ps) :
    Ranked r Γ (tuple ts) (packTy ps) := by
  induction h with
  | nil =>
    simpa [tuple] using (unit_typed (r := r) (Γ := Γ))
  | cons first tail ih =>
    simpa [tuple,packTy] using (pair_typed first ih)

theorem tuple_normal {ts : List Tm}
    (h : ∀ t ∈ ts, t.Normal) : (tuple ts).Normal := by
  induction ts with
  | nil => simp [tuple,unit,Tm.Normal]
  | cons t ts ih =>
    have ht : t.Normal := h t (by simp)
    have hts : ∀ u ∈ ts, u.Normal := by
      intro u hu
      exact h u (by simp [hu])
    simpa [tuple] using (pair_normal ht (ih hts))

end TLCA12.Offset.Fold
