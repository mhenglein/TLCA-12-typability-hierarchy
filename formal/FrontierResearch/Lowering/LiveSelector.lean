import FrontierResearch.Lowering.LiveLast
import FrontierResearch.Lowering.ApplicationResultRead

/-! The outer arrow of D cannot be instantiated away. -/
namespace FrontierResearch.Lowering.LiveSelector
open Problem5 Problem5.Omega Subject NormalInversion ConversionCore
open ObserverVariable (W K)
open LiveCollapse (D)
open ObserverPairs

private theorem concrete (elim : LookupNormalForm.Elim d a t)
    (cv : Conv a (.arr u v)) : Conv (.arr u v) t := by
  induction elim with
  | base => exact cv.sym
  | conv _ x _ ih => exact ih.trans x
  | inst _ _ ih => exact (arrow_not_all ih).elim

private theorem solid (h : HasType d g (.var i) t) (look : g[i]? = some a)
    (cv : Conv a (.arr u v)) (no : ∀ k b, ¬ Conv (.all k b) t) :
    Conv (.arr u v) t := by
  cases LookupNormalForm.of_hasType h rfl look with
  | elim e => exact concrete e cv
  | gen _ c _ => exact (no _ _ c).elim

/-- A bare D has no ordinary result even through implicit type operations. -/
theorem bare (h : HasType d g (.var i) t) (look : g[i]? = some a)
    (cv : Conv a D) (ot : Ordinary t) : False := by
  obtain ⟨_,_,_,ow,_,cx,_⟩ := arrow_parts ot (solid h look cv (fun _ _ e => all_disjoint ot e))
  exact all_disjoint ow cx

private theorem pieces (h : HasType d g (.var i) (.arr x y)) (look : g[i]? = some a)
    (cv : Conv a D) : Conv x W ∧ Conv W y := by
  have eq := solid h look cv (fun _ _ e => arrow_not_all e.sym)
  obtain ⟨_,l,r⟩ := convJoin eq
  obtain ⟨_,_,rfl,ax,ay⟩ := TraceLowering.star_arrow l
  obtain ⟨_,_,eq,bx,by'⟩ := TraceLowering.star_arrow r
  obtain ⟨rfl,rfl⟩ := Ty.arr.inj eq
  exact ⟨(starToConv bx).trans (starToConv ax).sym,
    (starToConv ay).trans (starToConv by').sym⟩

private theorem recover (h : ApplicationInversion.ApplicationView (.var i) u d g t)
    (look : g[i]? = some a) (cv : Conv a D) : HasType d g K t := by
  induction h generalizing a with
  | apply op arg =>
    exact .conv (F1.Embedding.hasType_embed (IdentityOperator.k_first _ _))
      (pieces op look cv).2 (LocalKinding.proper (.app op arg))
  | gen _ ih =>
    exact .gen (ih (Finite.map_getElem? (Ty.rename Nat.succ) look)
      (ConversionNormal.convRename cv Nat.succ))
  | inst _ k ih => exact .inst (ih look cv) k
  | conv _ c k ih => exact .conv (ih look cv) c k

/-- The argument has exactly W. K can replace the application in the
source proof, preserving every operation on its result. -/
theorem first (h : HasType d g (.app (.var i) u) t) (look : g[i]? = some a)
    (cv : Conv a D) : HasType d g u W ∧ HasType d g K t := by
  obtain ⟨_,_,op,arg⟩ := ApplicationResultRead.operands h
  have k : HasKind d W .star :=
    F1.Embedding.hasKind_embed (F1.Boundary.typing_is_proper (IdentityOperator.k_first d []))
  exact ⟨.conv arg (pieces op look cv).1 k,
    recover (ApplicationInversion.application_iff.mp h) look cv⟩

end FrontierResearch.Lowering.LiveSelector
