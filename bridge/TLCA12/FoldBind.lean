import TLCA12.FoldList

/-! Prevent a malformed field from gaining access to the outer
environment. Variables beyond the new declarations skip it. -/
namespace TLCA12.Offset.Fold
open FomegaCollapse

variable {K : List Kind} {r n : Nat} {Γ Δ : OCtx K} {A : Con K .star}
  {m : Tm} {ms : List Tm}

def hide (n k i : Nat) := if i < n then i else i + k

theorem lookup (Δ Γ : OCtx K) (i : Nat) :
    (Δ ++ Γ)[hide Δ.length Γ.length i]? = Δ[i]? := by
  unfold hide
  split
  next lt => exact List.getElem?_append_left lt
  next ge =>
    rw [List.getElem?_eq_none (by simp; omega),List.getElem?_eq_none (by omega)]

theorem restrict :
    Ranked r (Δ ++ Γ) (m.ren (hide Δ.length Γ.length)) A ↔ Ranked r Δ m A :=
  ⟨fun h => Ranked.unrename _ h (fun i _ hi => (lookup Δ Γ i).symm.trans hi),
   fun h => h.rename _ (fun i _ hi => (lookup Δ Γ i).trans hi)⟩

def bind (n : Nat) (ms : List Tm) (body : Tm) :=
  lets ms (body.ren (hide ms.length n))

theorem bind_iff (size : Γ.length = n) :
    Ranked r Γ (bind n ms m) A ↔ ∃ ps, Fields r Γ ms ps ∧ Ranked r ps m A := by
  rw [bind,lets_iff,← size]
  constructor
  · rintro ⟨ps,h,body⟩
    rw [h.length] at body
    exact ⟨ps,h,restrict.mp body⟩
  · rintro ⟨ps,h,body⟩
    exact ⟨ps,h,by rw [h.length]; exact restrict.mpr body⟩

end TLCA12.Offset.Fold
