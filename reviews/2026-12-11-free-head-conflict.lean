import FrontierResearch.Lowering.FreeHeadConflict
import FrontierResearch.Lowering.FixedConsumer

namespace FreeHeadConflictReview
open FrontierResearch FrontierResearch.Problem5 FrontierResearch.Problem5.Omega
open FrontierResearch.Lowering DomainProbe FreeHeadConflict FreeHeadLowering
open Subject
open FixedConsumer (twice U)

-- h x x in a context with free z at index 0 and h at index 1.
private abbrev H := Ty.arr P (.arr Q U)
private abbrev H' := Ty.arr P (.arr P U)
private abbrev original := Term.app (.lam twice) subject
private abbrev reduced := inst twice subject

private theorem kb : F1.HasKind d bottom .star := .all (.var rfl)
private theorem ku : F1.HasKind d U .star := .all (.arr (.var rfl) (.var rfl))
private theorem kp : F1.HasKind d P .star := Shared.closed_kind (F1.Boundary.typing_is_proper positive)
private theorem kq : F1.HasKind d Q .star := Shared.closed_kind (F1.Boundary.typing_is_proper padded)
private theorem kh : F1.HasKind d H .star := .arr kp (.arr kq ku)
private theorem kh' : F1.HasKind d H' .star := .arr kp (.arr kp ku)

private theorem extend (h : F1.HasType [] [bottom] subject t) :
    F1.HasType [] [bottom,w] subject t := by
  have raised := SubjectPreservation.typing_rename h id (g' := [bottom,w]) (by
    intro i a slot
    cases i with
    | zero => exact slot
    | succ => simp at slot)
  simpa only [rename_id] using raised

example : Step original reduced := .beta _ _

-- Distinct copies typecheck at the two requests.
theorem separate : F1.HasType [] [bottom,H] reduced U :=
  .app (.app (.var rfl kh) (extend positive)) (extend padded)

-- The receiving function forces both requests even if all result
-- types and all implicit type operations can be changed.
theorem fixed_rejects (d : List Kind) (t : Ty) :
    ¬ HasType d [bottom,H] original t := by
  intro h
  have wf : ∀ a ∈ [bottom,H], HasKind d a .star := by
    intro a mem
    simp at mem
    rcases mem with rfl | rfl
    · exact F1.Embedding.hasKind_embed kb
    · exact F1.Embedding.hasKind_embed kh
  obtain ⟨p,_,fn,prod⟩ := ApplicationResultRead.operands h
  have kind := LocalKinding.proper fn
  have param := LocalTrace.left kind
  have body := IdentityLookup.body_at_arrow fn wf param (LocalTrace.right kind)
  obtain ⟨_,_,left,second⟩ := ApplicationResultRead.operands body
  obtain ⟨_,r,head,first,read⟩ := ApplicationResultRead.at_arrow.mp left
  have lookup := (SharedLookup.slot_iff (F1.Embedding.hasKind_embed kh) (i := 2)
    (g := [p,bottom,H]) rfl).mp head
  obtain ⟨dom,cod⟩ := RigidAtoms.conv_arr_parts (SharedLookupExamples.arrow_lookup lookup)
  have kr := LocalTrace.right (LocalKinding.proper head)
  have tailKind := F1.Embedding.hasKind_embed (d := d) (F1.HasKind.arr kq ku)
  have tail : HasType d [Ty.arr Q U] (.var 0) r := .conv (.var rfl tailKind) cod kr
  have endUse := SharedLookup.applyUse (LookupNormalForm.of_hasType read rfl rfl) tail
  have dom2 := (RigidAtoms.conv_arr_parts (SharedLookupExamples.arrow_lookup endUse)).1
  exact incompatible prod wf
    ((SharedLookup.slot_iff param (i := 0) (g := [p,bottom,H]) rfl).mp
      (.conv first dom.sym (F1.Embedding.hasKind_embed kp)))
    ((SharedLookup.slot_iff param (i := 0) (g := [p,bottom,H]) rfl).mp
      (.conv second dom2.sym (F1.Embedding.hasKind_embed kq)))

-- Changing only h's second domain recovers an F₁ typing of the original.
theorem flexible : F1.HasType [] [bottom,H'] original U := by
  have x : F1.HasType [] [P,bottom,H'] (.var 0) P := .var rfl kp
  have h : F1.HasType [] [P,bottom,H'] (.var 2) H' := .var rfl kh'
  exact .app (.lam kp (.app (.app h x) x)) (extend positive)

private abbrev consumer := Term.lam (.lam Term.identity)
example : F1.HasType [] [] consumer H ∧ F1.HasType [] [] consumer H' :=
  ⟨.lam kp (.lam kq (.gen (.lam (.var rfl) (.var rfl (.var rfl))))),
   .lam kp (.lam kp (.gen (.lam (.var rfl) (.var rfl (.var rfl)))))⟩

#print axioms fixed_rejects
#print axioms flexible
end FreeHeadConflictReview
