import TLCA12.PaletteJoint

/-! Open an application just once. An implicit generalization above
it extends the same prefix on both sides. Closing the remaining kind
context yields exactly the instantiation needed by PaletteFamily. -/
namespace TLCA12.Offset.Palette
open FomegaCollapse Scheme

variable {K W : List Kind} {P Q : Con W .star} {i : Nat}
  {Γ : OCtx K} {A B F T : Con K .star} {u : Tm}

inductive Prefix (P Q : Con W .star) : {K : List Kind} →
    Con K .star → Con K .star → Prop where
  | base {K : List Kind} (s : KSub W K) (hs : KSub.Fits 1 s) :
      Prefix P Q (P.sub s) (Q.sub s)
  | all {K : List Kind} {j : Kind} {A B : Con (j::K) .star} :
      j.order ≤ 1 → Prefix P Q A B → Prefix P Q (.all j A) (.all j B)

theorem Prefix.fit (h : Prefix P Q A B) (hq : Q.Fits 1) : B.Fits 1 := by
  induction h with
  | base _ hs => exact hq.sub hs
  | all hj _ ih => exact ⟨hj,ih⟩

theorem Prefix.finish (h : Prefix P Q A B) (bound : Bounded 1 K) :
    ∃ a : Instance W, a.ty P = close A ∧ a.ty Q = close B := by
  induction h with
  | base s hs => exact ⟨⟨_,s,bound,hs⟩,rfl,rfl⟩
  | all hj _ ih =>
    apply ih
    intro k hk
    rcases List.mem_cons.mp hk with rfl | hit
    · exact hj
    · exact bound _ hit

theorem openCall (h : Ranked 1 Γ (.ap (.var i) u) T)
    (look : Γ[i]? = some F) (joint : JointRange 1 P Q F)
    (hp : P.Fits 1) (hq : Q.Fits 1) :
    ∃ A B, Prefix P Q A B ∧ Ranked 1 Γ u A ∧ Ranked 1 [B] (.var 0) T := by
  generalize eq : Tm.ap (.var i) u = t at h
  induction h with
  | var | lam => contradiction
  | ap fn arg =>
    cases eq
    cases joint_var fn look joint with
    | all e => exact False.elim e.arr_all
    | arr e s hs a b =>
      refine ⟨_,_,.base s hs,.conv arg (e.arr_inj.1.trans a) (hp.sub hs),?_⟩
      exact .conv (.var rfl (hq.sub hs)) (e.arr_inj.2.trans b).symm fn.fits.2
  | gen _ hj ih =>
    obtain ⟨A,B,p,x,y⟩ := ih (by simp [OCtx.wk,look]) (joint.ren KRen.wk) eq
    exact ⟨_,_,.all hj p,.gen x hj,generalizeOne (p.fit hq) y hj⟩
  | inst a _ ha ih =>
    obtain ⟨A,B,p,x,y⟩ := ih look joint eq
    exact ⟨A,B,p,x,.inst a y ha⟩
  | conv _ e fit ih =>
    obtain ⟨A,B,p,x,y⟩ := ih look joint eq
    exact ⟨A,B,p,x,.conv y e fit⟩

theorem recoverCall {Γ : OCtx []} {F T : Con [] .star}
    (h : Ranked 1 Γ (.ap (.var i) u) T)
    (look : Γ[i]? = some F) (joint : JointRange 1 P Q F)
    (hp : P.Fits 1) (hq : Q.Fits 1) :
    ∃ a : Instance W, Ranked 1 Γ u (a.ty P) ∧ Ranked 1 [a.ty Q] (.var 0) T := by
  obtain ⟨A,B,p,x,y⟩ := openCall h look joint hp hq
  obtain ⟨a,e,f⟩ := p.finish (by simp [Bounded])
  exact ⟨a,by rw [e]; exact x,by rw [f]; exact y⟩

end TLCA12.Offset.Palette
