import FrontierResearch.Lowering.ArrowRequests
import FrontierResearch.Lowering.BoundHeadFamilies

/-! A bound head remains visible to the actual callers of an Fω declaration.
Its arguments and the whole result can be recovered separately in each row. -/
namespace FrontierResearch.Lowering.BoundHeadSource

open Problem5 Problem5.Omega ConversionCore ConversionNormal
open FiniteClients GenericInterfaceSelectors OpenObservations LookupHeads
open DomainHeads BoundHeadFamilies

private structure Row (ks : List Kind) (j m : Nat) (t : Ty) where
  context : List Kind
  inputs : Fin m → Ty
  result : Ty
  first : F1.FirstContext context
  kinds : ∀ l, F1.HasKind (ks ++ context) (inputs l) .star
  resultKind : F1.HasKind context result .star
  endpoint : Conv (quantify context (.arr (quantify ks (applyVector (.var j) inputs)) result)) t

private theorem of_arrow {ks outer ds : List Kind} {j : Nat} {h : Kind} {b dom cod t : Ty}
    (localHead : j < ks.length) (sp : HeadSpine (ks ++ outer) j h .star b) (xs : List Ty)
    (ctx : F1.FirstContext ds) (kd : F1.HasKind ds dom .star) (kr : F1.HasKind ds cod .star)
    (actual : Conv ((quantify ks b).subst (prefixSub xs)) dom)
    (back : Conv (quantify ds (.arr dom cod)) t) :
    F1.FirstContext ks ∧ ks[j]? = some (arrows (width b) .star) ∧ Nonempty (Row ks j (width b) t) := by
  rw [IdentityDomain.quantify_subst] at actual
  obtain ⟨low, body, kb, specialized⟩ := ArrowRequests.first_prefix kd actual
  obtain ⟨look, v, kinds, recovered⟩ :=
    recover sp _ (ProducersSyntax.lift_local _ localHead) kb specialized
  rw [List.getElem?_append_left localHead] at look
  exact ⟨low,look,⟨⟨ds,v,cod,ctx,kinds,kr,
    (quantify_conv ds (.arr ((quantify_conv ks (recovered.trans specialized.sym)).trans actual) .refl)).trans back⟩⟩⟩

/-- For every finite family of exact first-order callers of this source,
one closed first-order declaration retains the bound head and serves them all.
Even the unrestricted codomain can vary independently across callers. -/
theorem family (ka : HasKind [] a .star) (shape : Conv a (quantify outer (.arr (quantify ks b) r)))
    (head : BoundHead ks outer b) (t : Fin n → Ty) (kt : ∀ i, F1.HasKind [] (t i) .star)
    (use : ∀ i, HasType [] [a] (.var 0) (t i)) :
    ∃ p, F1.HasType [] [] Term.identity p ∧ ∀ i, F1.HasType [] [p] (.var 0) (t i) := by
  cases n with
  | zero => exact ⟨_,F1.polymorphicIdentity,fun i => i.elim0⟩
  | succ n =>
    obtain ⟨j,h,localHead,sp⟩ := head
    have each (i : Fin (n+1)) :
        F1.FirstContext ks ∧ ks[j]? = some (arrows (width b) .star) ∧
        Nonempty (Row ks j (width b) (t i)) := by
      obtain ⟨ds,xs,D,R,ctx,_,kd,kr,actual,_,back⟩ :=
        ArrowRequests.extract ka shape (use i) (kt i)
      exact of_arrow localHead sp xs ctx kd kr actual back
    let row i := Classical.choice (each i).2.2
    obtain ⟨p,prod,calls⟩ := join_rows ks (each 0).1 (each 0).2.1
      (fun i => (row i).inputs) (fun i => (row i).result) (fun i => (row i).first)
      (fun i => (row i).kinds) (fun i => (row i).resultKind)
    exact ⟨p,prod,fun i => .conv (calls i) (ConversionReflection.reflect_conv
      (F1.Boundary.typing_is_proper (calls i)) (kt i) (row i).endpoint) (kt i)⟩

end FrontierResearch.Lowering.BoundHeadSource
