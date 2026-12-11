import FrontierResearch.Lowering.CanonicalCutSubstitution
import FrontierResearch.Lowering.ProperInputs

/-! Independent checks on hole order, scope and unequal operation arities. -/
namespace CanonicalCutReview
open FrontierResearch FrontierResearch.Lowering Problem5 Problem5.Omega
open CanonicalCuts GenericInterfaceSelectors FiniteClients ArrowObservationAlgebra

private def frame (t : Ty) := Ty.all Rigid.unary (.arr (t.rename Nat.succ) (.app (.var 0) (t.rename Nat.succ)))
private def expected := Operation.all Rigid.unary (.arr .hole (.app (.bound 0) .hole))
private abbrev U := Rigid.unitTy
private abbrev V := Ty.arr U U

example : (extract [] [.star] (frame (.var 0))).operation = expected ∧
    (extract [] [.star] (frame (.var 0))).children = [.var 0,.var 0] := by decide
example : (extract [] [] (frame U)).operation = expected ∧
    (extract [] [] (frame U)).children = [U,U] := by decide

-- Replacing the occurrence of the bound F by an ambient unary function
-- removes the dependency on F. The entire arrow body then becomes one hole.
example : (extract [] [Rigid.unary] (.all Rigid.unary (.arr U (.app (.var 1) U)))).operation =
    .all Rigid.unary .hole := by decide

private theorem ku : HasKind [] U .star := .all (.arr (.var rfl) (.var rfl))
private def pair (i : Fin 2) : Ty := if i.val = 0 then U else V
private def noArgs : Fin 0 → Ty := Fin.elim0
private theorem noKinds (i : Fin 0) : HasKind [] (noArgs i) .star := Fin.elim0 i
private theorem kp (i : Fin 2) : HasKind [] (pair i) .star := by
  unfold pair; split
  · exact ku
  · exact .arr ku ku

-- A binary projection and a nullary function agree at a nonconstant pair.
-- Switching which coordinate is selected destroys that equality.
example :
    (ProperInputs.fill (ofKind (ProperInputs.probe_kind
      (F1.Embedding.hasKind_embed (projection_kind (d := []) (1 : Fin 2)))))
      (fun i => ofKind (kp i))).raw =
    (ProperInputs.fill (ofKind (ProperInputs.probe_kind (n := 0) (HasKind.arr ku ku)))
      (fun i => ofKind (noKinds i))).raw := by
  apply (ProperInputs.equal_iff (F1.Embedding.hasKind_embed (projection_kind (d := []) (1 : Fin 2)))
    (n := 2) (m := 0) (HasKind.arr ku ku) kp noKinds).mp
  exact selects_raw (1 : Fin 2) pair

example : ¬ Conv (applyVector (projection (0 : Fin 2)) pair) V := by
  intro cv
  have contra : Conv U V := (selects_raw (0 : Fin 2) pair).sym.trans cv
  exact (by decide : U ≠ V) (ObserverPairs.same_normal
    ((ConversionKeys.isNormal_iff _).mp (by decide)) ((ConversionKeys.isNormal_iff _).mp (by decide)) contra)

end CanonicalCutReview
