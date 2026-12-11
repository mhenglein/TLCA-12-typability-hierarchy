import FrontierResearch.Lowering.ProbeWide
import FrontierResearch.Lowering.ProbeSelfCalls
import FrontierResearch.Lowering.FreeHeadConflict

namespace ProbeMixedReview
open FrontierResearch FrontierResearch.Problem5 FrontierResearch.Problem5.Omega
open FrontierResearch.Lowering DomainProbe ProbeRequests CriticalDemands ProbeMixed
open FreeHeadLowering (bottom)

private abbrev U := Ty.all .star (.arr (.var 0) (.var 0))
private abbrev H (a : Ty) := Ty.arr a (.arr U U)
private abbrev V := Ty.all .star (.arr U U)
private abbrev old := Ty.arr V U
private abbrev body (v : Term) := Term.lam (.app (.app (.var 0) (.var 1)) (.app (.var 1) v))
private abbrev b := body Term.selfApp
private abbrev un := Kind.arr .star .star
private abbrev bin := Kind.arr .star un
private abbrev big := [un,bin]
private abbrev A := row big bottom bottom bottom U
private abbrev Q := FreeHeadConflict.Q
private theorem kb : F1.HasKind d bottom .star := .all (.var rfl)
private theorem ku : F1.HasKind d U .star := .all (.arr (.var rfl) (.var rfl))
private theorem fa : F1.FirstContext big := ⟨inferInstance,inferInstance,trivial⟩
private theorem wide : Request big [] A := .arrow fa kb kb kb ku
private theorem short : Request [.star] [] Q :=
  .all (.arrow ⟨inferInstance,trivial⟩ (.var rfl) (.var rfl)
    (.all (.arr (.var rfl) (.var rfl)))
    (.all (.arr (.all (.arr (.var rfl) (.var rfl))) (.all (.arr (.var rfl) (.var rfl))))))
private theorem empty : Request [] [] P :=
  .all (.arrow trivial (.var rfl) (.var rfl) (.arr (.var rfl) (.var rfl))
    (.arr (.arr (.var rfl) (.var rfl)) (.arr (.var rfl) (.var rfl))))
private theorem called : Request [.star] [] old :=
  .arrow ⟨inferInstance,trivial⟩ (.var rfl) (.var rfl) ku ku

-- The local receiver fixes a at the bare occurrence. The second copy
-- takes a lambda, initially at the one-slot list.
private theorem mark (req : Request r [] a) (v : BodyReads 1 subject [] [H a] m V []) :
    Reads 1 (body m) subject [] [] (.arr (H a) U) [a,old] := by
  have prod := ProbeRealization.of_request req
  have kh := F1.HasKind.arr (F1.Boundary.typing_is_proper prod) (.arr ku ku)
  have h : BodyReads 1 subject [] [H a] (.var 0) (H a) [] := .other (by simp) (.var rfl kh)
  have l : BodyReads 1 subject [] [H a] (.var 1) a [a] :=
    .copy (SubjectPreservation.typing_weaken_head prod (H a))
  have r : BodyReads 1 subject [] [H a] (.var 1) old [old] :=
    .copy (SubjectPreservation.typing_weaken_head (ProbeRealization.of_request called) (H a))
  exact .root (.lam kh (.app (.app h l) (.app r v)))

private theorem read (req : Request r [] a) : Reads 1 b subject [] [] (.arr (H a) U) [a,old] := by
  have y : BodyReads 1 subject [.star] [U,(H a).rename Nat.succ] (.var 0) U [] :=
    .other (by simp) (.var rfl ku)
  have v : BodyReads 1 subject [] [H a] Term.selfApp V [] :=
    .gen (.lam ku (.app (.inst y ku) y))
  exact mark req v

theorem conflict : ¬ Common 1 subject [A,old] := by
  intro common
  obtain ⟨r,all⟩ := (ProbeSharing.common_iff (by decide)).mp common
  have eq := (ProbeSharing.unique wide (all A (by simp))).trans
    (ProbeSharing.unique called (all old (by simp))).symm
  cases eq

example : F1.HasType [] [bottom] (Subject.inst b subject) (.arr (H P) U) := (read empty).reduct

-- The identity works even with an empty bare prefix. Keep h fixed.
theorem restore_identity :
    F1.HasType [] [bottom] (ProbeSelfCalls.client Term.identity) (.arr (H P) U) := by
  let accept := fun v => decide (v = Term.identity)
  have base : StartsEmpty accept := by
    intro v hit
    have eq : v = Term.identity := of_decide_eq_true hit
    subst v
    have k := F1.HasKind.arr (kb (d := [])) kb
    exact ⟨⟨_,rfl⟩,_,.lam k (.var rfl k),_,_,.refl,_,_,.refl⟩
  have id : BodyReads 1 subject [] [H P] Term.identity V [] :=
    .gen (.lam ku (.other (by simp) (.var rfl ku)))
  exact one_bare (d := []) (n := 1) (a := P) trivial (by decide) (mark empty id) base rfl

-- Fix the receiver's type at P → U → U. The reduct above works,
-- yet no choice of result for the body restores this type, even in Fω.
theorem fixed_rejects (d : List Kind) (z : Ty) :
    ¬ HasType d [bottom] (ProbeSelfCalls.client Term.selfApp) (.arr (H P) z) := by
  intro src
  have kp := Shared.closed_kind (d := d) (F1.Boundary.typing_is_proper positive)
  obtain ⟨r,req,ne⟩ := ProbeSelfCalls.required src (ProbeSharing.wf (n := 1)) kp
  exact ne (ProbeSharing.unique req empty)

-- Change only the receiver's first input to Q. One slot now suffices.
theorem changed : F1.HasType [] [bottom] (ProbeSelfCalls.client Term.selfApp) (.arr (H Q) U) :=
  ProbeSelfCalls.available short (by decide) ku ku

-- A unary constructor alone also suffices. The receiver type is open.
private abbrev Z := Ty.var 0
private abbrev openA := row [un] bottom bottom bottom Z
private theorem openReq : Request [un] [.star] openA :=
  .arrow ⟨inferInstance,trivial⟩ kb kb kb (.var rfl)
theorem live : F1.HasType [.star] [bottom] (ProbeSelfCalls.client Term.selfApp)
    (.arr (.arr openA (.arr U Z)) Z) := by
  have example1 := ProbeSelfCalls.available openReq (by decide) ku (F1.HasKind.var rfl (i := 0))
  exact (ProbeSelfCalls.lower (F1.Boundary.typing_is_proper (ProbeRealization.of_request openReq))
    ku (.var rfl (i := 0))).mp (F1.Embedding.hasType_embed example1)

-- No ★ occurs in big. Even the original, conflicting operator list
-- [A,old] can now give a proof with the receiver still at H A.
theorem repaired : F1.HasType [] [bottom] (ProbeSelfCalls.client Term.selfApp) (.arr (H A) U) := by
  have retained : kept ProbeWide.literal 0 b [A,old] = [A] := rfl
  exact ProbeWide.restore (d := []) (n := 1) trivial (by decide) (read wide) fa (by decide)
    (by simpa [retained] using wide)

-- The filter recurses inside arguments and tracks binders. A non-lambda
-- call and a bare value supplied to a local head are retained.
example (t u : Ty) : kept ProbeWide.literal 0
    (.app (.var 0) (.lam (.app (.var 0) (.var 1)))) [t,u] = [u] := rfl
example (t : Ty) : kept ProbeWide.literal 0 (.app (.var 0) (.var 1)) [t] = [t] := rfl
example (t : Ty) : kept ProbeWide.literal 0 (.app (.var 1) (.var 0)) [t] = [] := rfl

-- An argument previously using three binders can move to two.
theorem shrunk : ProbePadding.Fits big [] [] Term.identity := by
  have wf : SubjectPreservation.WellFormed [] [] := by simp [SubjectPreservation.WellFormed]
  have k := F1.HasKind.arr (kb (d := [])) kb
  have base : ProbePadding.Fits [] [] [] Term.identity :=
    ⟨_,.lam k (.var rfl k),_,_,.refl,_,_,.refl⟩
  have long : ProbePadding.Fits [.star,.star,.star] [] [] Term.identity :=
    ProbePadding.pad (l := []) wf base trivial ⟨inferInstance,inferInstance,inferInstance,trivial⟩
  exact ProbeWide.retype wf long fa (by decide)

#print axioms restore_identity
#print axioms fixed_rejects
#print axioms changed
#print axioms live
#print axioms repaired
#print axioms shrunk

end ProbeMixedReview
