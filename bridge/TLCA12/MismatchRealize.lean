import TLCA12.MismatchRecover
import TLCA12.MismatchLabels

/-! Compile a selector-based typing to one simultaneous action.
The choice of action is existential and can depend on the target order. -/
namespace TLCA12.Offset.Mismatch
open FomegaCollapse Scheme

variable {X : Type} {D : Alphabet X} {u v : List X} {r : Nat}
  {K : List Kind} {j : Kind} {m : Tm}

def singleton (U : Con K j) : KSub [j] K
  | _, .top => U
  | _, .old x => nomatch x

theorem singletonFit {U : Con K j} (fit : U.Fits r) : KSub.Fits r (singleton U) := by
  intro i x _
  cases x with
  | top => exact fit
  | old y => cases y

theorem specialize {U : Con K j} {L : Con [] j} {S : Action D r K}
    (h : U.sub (S.seq u) = L.ren (fromEmpty K)) (A : Con [j] .star) :
    S.run u (A.sub (singleton U)) = (A.openAt L).ren (fromEmpty K) := by
  rw [← S.seq_eq, Con.sub_sub, Con.openAt, Con.sub_ren]
  congr 1
  funext k x
  cases x with
  | top => exact h
  | old y => cases y

theorem realize [DecidableEq X] (inc : ¬ Compatible D u v) (hr : 1 ≤ r)
    (h : Selected m) : Sol D r u v m := by
  obtain ⟨A,B,b,g,e⟩ := h
  obtain ⟨V,S,U,fit,a,d⟩ := realizeTwo inc (j := Flag)
    (show Flag.order ≤ r from hr) ((leftFit []).mono hr) ((rightFit []).mono hr)
  have ok := singletonFit fit
  apply sol_iff.mpr
  refine ⟨V,S,A.sub (singleton U),B.sub (singleton U),(b.mono hr).sub ok,
    (g.mono hr).sub _ ok,?_⟩
  rw [specialize a,specialize d]
  exact (e.mono hr).ren (fromEmpty V)

end TLCA12.Offset.Mismatch
