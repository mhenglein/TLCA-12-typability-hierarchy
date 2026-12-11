import FrontierResearch.Lowering.ProbeRequests
import FrontierResearch.Lowering.ArrowRequests

/-! Recover first-order payloads and the exact original endpoint,
even when an unrestricted conversion hid the quantified arrows. -/
namespace FrontierResearch.Lowering.ProbeReflection

open Problem5 Problem5.Omega OpenObservations
open ProbeRequests ArrowPrefixes CallDichotomy
open ConversionCore ConversionNormal ConversionReflection

private theorem arrow_parts_f1 {d : List Kind} {a b c : Ty}
    (hc : F1.HasKind d c .star) (cv : Conv (.arr a b) c) :
    ∃ x y, F1.HasKind d x .star ∧ F1.HasKind d y .star ∧
      Conv a x ∧ Conv b y := by
  let nk := ConversionKeys.key (F1.Embedding.hasKind_embed hc)
  have nkf : F1.HasKind d nk.val .star :=
    (F1.conv_wellKinded (ConversionReflection.key_in_f1 hc)).2
  obtain ⟨z, l, r⟩ := convJoin (cv.trans nk.property.2)
  obtain ⟨x, y, root, lx, ly⟩ := TraceLowering.star_arrow l
  have same := ConversionNormal.normalStarEq nk.property.1 r
  have nEq : nk.val = .arr x y := same.symm.trans root
  have kindArr : F1.HasKind d (.arr x y) .star := nEq ▸ nkf
  cases kindArr with
  | arr hx hy => exact ⟨x, y, hx, hy, starToConv lx, starToConv ly⟩

/-- Read an F₁ endpoint below a prescribed unrestricted prefix. -/
private theorem expose {qs d : List Kind} {a b t : Ty}
    (kt : F1.HasKind d t .star)
    (cv : Conv t (quantify qs (.arr a b))) :
    F1.FirstContext qs ∧ ∃ x y,
      F1.HasKind (qs ++ d) x .star ∧ F1.HasKind (qs ++ d) y .star ∧
      Conv a x ∧ Conv b y := by
  obtain ⟨ctx, body, kb, bodycv⟩ :=
    ArrowRequests.first_prefix kt (cv := cv.sym)
  obtain ⟨x, y, kx, ky, ax, byconv⟩ := arrow_parts_f1 kb bodycv
  exact ⟨ctx, x, y, kx, ky, ax, byconv⟩

private theorem close_request (qs : List Kind) (first : F1.FirstContext qs)
    (h : Request r (qs ++ e) t) : Request r e (quantify qs t) := by
  induction qs generalizing e t with
  | nil => exact h
  | cons k qs ih =>
    haveI : F1.FirstKind k := first.1
    apply ih first.2
    exact .all (by simpa [List.append_assoc] using h)

theorem extract (k : F1.HasKind e t .star) (h : Form (Pair r) t) : Request r e t := by
  obtain ⟨q,a,b,c,d,shape⟩ := ArrowPrefixes.describe h
  obtain ⟨fq,x,y,kx,ky,cx,cy⟩ := expose k shape
  obtain ⟨fr,u,v,ku,kv,cu,cv⟩ := expose kx cx.sym
  obtain ⟨_,a',b',ka,kb,ca,cb⟩ := expose ku cu.sym
  have form : Request r (q ++ e) (row r a' b' v y) := .arrow fr ka kb kv ky
  have kind : F1.HasKind e (quantify q (row r a' b' v y)) .star :=
    BinderMaps.quant_kind fq (.arr (BinderMaps.quant_kind fr
      (.arr (BinderMaps.quant_kind fr (.arr ka kb)) kv)) ky)
  have eq : Conv t (quantify q (row r a' b' v y)) := shape.trans
    (quantify_conv q (.arr (quantify_conv r (.arr (quantify_conv r (.arr ca cb)) cv)) cy))
  exact .conv (close_request q fq form) (reflect_conv kind k eq.sym)

end FrontierResearch.Lowering.ProbeReflection
