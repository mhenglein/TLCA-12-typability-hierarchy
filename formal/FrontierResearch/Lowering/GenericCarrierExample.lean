import FrontierResearch.Lowering.GenericCarrier
import FrontierResearch.Lowering.LocalConflict

/-! A closed control for `shared_two_uses`.  The argument is K, the shared
function is the polymorphic identity, and the continuation is K again.  The
first ordinary parameter makes the two observed inputs equal; the second
parameter leaves them visibly different. -/

namespace FrontierResearch
namespace Lowering
namespace GenericCarrierExample

open Problem5 Problem5.Omega
open ConversionCore ConversionNormal ConversionKeys
open FiniteClients TransportShape TransportFamily TransportFamilyUses
open LocalKinding LocalProjection
open Finite (SlotExpr)
open GenericCarrier

private abbrev u : Ty := Rigid.unitTy
private abbrev twice : Ty := Ty.arr u u
private abbrev labels : List Ty := twoObservations
private abbrev i : Fin labels.length := observationZeroIndex
private abbrev j : Fin labels.length := observationOneIndex

private def args (k : Fin labels.length) : Ty :=
  if k.val = 0 then .abs .star (.var 1) else .abs .star u

private def e : SlotExpr labels :=
  .arr (.slot i) (.arr (.slot j) (.slot i))

private theorem uk : HasKind d u .star :=
  .all (.arr (.var rfl) (.var rfl))

private theorem twice_kind : HasKind d twice .star := .arr uk uk

private def one : Use [] .star :=
  ⟨u, uk, LocalConflict.inspect, LocalConflict.inspect_kind⟩

private def two : Use [] .star :=
  ⟨twice, twice_kind, LocalConflict.inspect, LocalConflict.inspect_kind⟩

private theorem args_kind (k : Fin labels.length) :
    HasKind [.star] (args k) Finite.unaryKind := by
  unfold args
  split
  · exact .abs (.var rfl)
  · exact .abs uk

private theorem source_p :
    HasType [] [] Term.kestrel
      (Ty.all .star (scheme args e)) := by
  have left : HasKind [Finite.highKind, .star]
      (body args 0 (.slot i)) .star :=
    .app (.var rfl) (.abs (.var rfl))
  have right : HasKind [Finite.highKind, .star]
      (body args 0 (.slot j)) .star :=
    .app (.var rfl) (.abs uk)
  exact .gen (.gen (.lam left (.lam right (.var rfl left))))

private theorem source_f :
    HasType [] [] Term.identity
      (Ty.all .star (.arr (scheme args e) (scheme args e))) := by
  have sk : HasKind [.star] (scheme args e) .star :=
    scheme_kind (fun k => args_kind k) e
  exact .gen (.lam sk (.var rfl sk))

private theorem source_k :
    HasType [] [] Term.kestrel
      (.arr (one.out args e)
        (.arr
          (two.out args e) (one.out args e))) := by
  exact .lam (one.kind (fun k => args_kind k) e)
    (.lam (two.kind (fun k => args_kind k) e)
      (.var rfl (one.kind (fun k => args_kind k) e)))

private theorem target_p :
    F1.HasType [] [] Term.kestrel (Ty.all .star (lowScheme labels e)) := by
  simpa [lowScheme, e, i, j, labels, twoObservations,
    observationZeroIndex, observationOneIndex, SlotExpr.first, Finite.closeSlots] using
    (show F1.HasType [] [] Term.kestrel
      (.all .star (.all .star (.all .star
        (.arr (.var 0) (.arr (.var 1) (.var 0)))))) from
      .gen (.gen (.gen (.lam (.var rfl)
        (.lam (.var rfl) (.var rfl (.var rfl)))))))

private theorem target_f :
    F1.HasType [] [] Term.identity
      (Ty.all .star (.arr (lowScheme labels e) (lowScheme labels e))) := by
  have lk : F1.HasKind [.star] (lowScheme labels e) .star :=
    target_kind (d := [.star]) e
  exact .gen (.lam lk (.var rfl lk))

private theorem target_k (R : Reader) :
    F1.HasType [] [] Term.kestrel
      (.arr (translate R (one.kind (fun k => args_kind k) e))
        (.arr (translate R (two.kind (fun k => args_kind k) e))
          (translate R (one.kind (fun k => args_kind k) e)))) := by
  exact .lam (translate_kind R (one.kind (fun k => args_kind k) e))
    (.lam (translate_kind R (two.kind (fun k => args_kind k) e))
      (.var rfl (translate_kind R (one.kind (fun k => args_kind k) e))))

def closedClient : Term :=
  .app (.app (.app sharedClient Term.kestrel) Term.identity) Term.kestrel

private def closedSourceType : Ty :=
  one.out args e

private def closedTargetType (R : Reader) : Ty :=
  translate R (one.kind (fun k => args_kind k) e)

theorem closed_same_term (R : Reader) :
    HasType [] [] closedClient closedSourceType ∧
      F1.HasType [] [] closedClient (closedTargetType R) := by
  have both := shared_two_uses R one two e (fun k => args_kind k)
    (one.kind (fun k => args_kind k) e)
  refine ⟨?_, ?_⟩
  · have h := HasType.app (HasType.app (HasType.app both.1 source_p) source_f) source_k
    simpa [closedClient, closedSourceType] using h
  · have h := F1.HasType.app
      (F1.HasType.app (F1.HasType.app both.2 target_p) target_f) (target_k R)
    simpa [closedClient, closedTargetType] using h

theorem first_inputs_coalesce :
    Conv (instantiate (args i) u) (instantiate (args j) u) := by
  change Conv (instantiate (args i) u) (instantiate (args i) u)
  exact .refl

theorem second_inputs_distinct :
    ¬ Conv (instantiate (args i) twice) (instantiate (args j) twice) := by
  let hi : HasKind [] (instantiate (args i) twice) Finite.unaryKind :=
    kind_inst (args_kind i) twice_kind
  let hj : HasKind [] (instantiate (args j) twice) Finite.unaryKind :=
    kind_inst (args_kind j) twice_kind
  intro h
  have ni : BetaNormal (instantiate (args i) twice) :=
    (isNormal_iff _).mp rfl
  have nj : BetaNormal (instantiate (args j) twice) :=
    (isNormal_iff _).mp rfl
  have clash := (key_eq_iff hi hj).mpr h
  rw [key_of_normal _ ni .refl, key_of_normal _ nj .refl] at clash
  cases clash

end GenericCarrierExample
end Lowering
end FrontierResearch
