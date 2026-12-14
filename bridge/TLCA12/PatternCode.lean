import TLCA12.PatternDraw

/-! Turn a replacement expression into a constructor of order at most one. -/
namespace TLCA12.Offset.Pattern
open FomegaCollapse Scheme SpanTest
variable {V : Type} {K W : List Kind} {i : Kind} {xs : List V}

noncomputable def code (xs : List V) (g : V → Con K (arity xs .star))
    (a : Expr V) : Con K (arity xs .star) :=
  lambdas xs (draw xs (fun v => (g v).ren (outer K (kinds xs))) (slot K xs) a)

variable {g : V → Con K (arity xs .star)}

theorem code.ok (fg : ∀ v, (g v).Fits 1) (a : Expr V) : (code xs g a).Fits 1 :=
  lambdas.ok (i := .star) (Nat.zero_le _)
    (draw.ok (fun v => (fg v).ren _)
      (fun v => (slot.ok _ _ v).mono (Nat.zero_le 1)) _)

theorem code.beta (l : ∀ v, v ∈ xs) (p : V → Ty K) (a : Expr V) :
    (apps (i := .star) p xs (code xs g a)).Conv (draw xs g p a) := by
  unfold code
  have b := Pattern.beta KSub.identity p (draw xs (fun v => (g v).ren (outer K (kinds xs))) (slot K xs) a)
  rw [Con.sub_id,draw.sub] at b
  have h (v) : ((g v).ren (outer K (kinds xs))).sub (inst p KSub.identity xs) = g v := by
    rw [Con.ren_eq_sub,Con.sub_sub]
    have e : (fun ⦃j⦄ (z : KVar K j) => ((outer K (kinds xs)).toSub z).sub (inst p KSub.identity xs)) = KSub.identity := by
      funext i z
      exact inst.outer p KSub.identity xs z
    rw [e,Con.sub_id]
  rw [funext h,funext (fun v => inst.slot p KSub.identity v (l v))] at b
  exact b

end TLCA12.Offset.Pattern
