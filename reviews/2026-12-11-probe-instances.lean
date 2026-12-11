import FrontierResearch.Lowering.ProbeInstances
import FrontierResearch.Lowering.FreeHeadConflict
import FrontierResearch.Lowering.FixedConsumer

namespace ProbeInstancesReview
open FrontierResearch FrontierResearch.Problem5 FrontierResearch.Problem5.Omega
open FrontierResearch.Lowering ProbeInstances DomainProbe FreeHeadLowering
open FixedConsumer (twice U)

private theorem kb : F1.HasKind e bottom .star := .all (.var rfl)
private theorem ku : F1.HasKind e U .star := .all (.arr (.var rfl) (.var rfl))
private abbrev X := Ty.arr (.arr (.arr bottom U) U) U
private abbrev Y := Ty.arr (.arr (.arr U bottom) bottom) (.arr U U)
private abbrev H := Ty.arr X (.arr Y U)

private theorem x : Request [] X := .arrow kb ku ku ku
private theorem y : Request [] Y := .arrow ku kb kb (.arr ku ku)
private theorem originalP : Request [] P := by
  have v : F1.HasKind [.star] (.var 0) .star := .var rfl
  have a := F1.HasKind.arr v v
  exact .all (.arrow v v a (.arr a a))

example : ¬ Conv X Y := by
  intro eq
  exact NormalInversion.arrow_not_all (RigidAtoms.conv_arr_parts eq).2.sym

-- Both the open constructor application and the unrelated result can vary.
example : Request [] (.all (.arr .star .star) (.all .star
    (.arr (.arr (.arr (.app (.var 1) (.var 0)) U) bottom) (.var 0)))) :=
  .all (.all (.arrow (.app (.var rfl) (.var rfl)) ku kb (.var rfl)))

example : CriticalDemands.Common 1 subject [X,Y,P,X] := by
  apply common
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl
  · exact x
  · exact y
  · exact originalP
  · exact x

-- The exact Q of #151 is still outside, even allowing arbitrary conversions.
theorem boundary : ¬ Request [] FreeHeadConflict.Q := by
  intro req
  apply FreeHeadConflict.conflict.2.2
  apply common
  intro t mem
  simp at mem
  rcases mem with rfl | rfl
  · exact originalP
  · exact req

-- h demands different types. Both arguments use one entry for the original N.
theorem fixed_receiver :
    F1.HasType [] [bottom,H] (.app (.lam twice) subject) U := by
  have root : F1.HasType [] [bottom,H] subject scheme := by
    have raised := SubjectPreservation.typing_rename universal id (g' := [bottom,H]) (by
      intro i t slot
      cases i with
      | zero => exact slot
      | succ => simp at slot)
    simpa only [Subject.rename_id] using raised
  have k := F1.Boundary.typing_is_proper root
  have f : F1.HasType [] [scheme,bottom,H] (.var 0) scheme := .var rfl k
  have left := CallCompatibleIdentity.use_at (serves x) f
  have right := CallCompatibleIdentity.use_at (serves y) f
  have kh := F1.HasKind.arr (F1.Boundary.typing_is_proper left)
    (.arr (F1.Boundary.typing_is_proper right) ku)
  have h : F1.HasType [] [scheme,bottom,H] (.var 2) H := .var rfl kh
  exact .app (.lam k (.app (.app h left) right)) root

#print axioms fixed_receiver
#print axioms boundary
end ProbeInstancesReview
