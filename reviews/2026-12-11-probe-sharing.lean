import FrontierResearch.Lowering.ProbeSharing
import FrontierResearch.Lowering.ProbeFamilies
import FrontierResearch.Lowering.FixedConsumer

namespace ProbeSharingReview
open FrontierResearch FrontierResearch.Problem5 FrontierResearch.Problem5.Omega
open FrontierResearch.Lowering DomainProbe ProbeRequests ProbeSharing CriticalDemands
open FreeHeadLowering (bottom)
open FixedConsumer (U twice)

private abbrev un := Kind.arr .star .star
private abbrev high := Kind.arr un .star
private abbrev idT := Ty.abs .star (.var 0)
private abbrev r := [Kind.star,un]
private abbrev f (i j : Nat) := Ty.app (.var i) (.var j)
private abbrev target (d : Ty) := row r (f 3 0) (f 1 2) (f 1 0) d
private abbrev X := target bottom
private abbrev Y := target U
private abbrev src := Ty.all high (target (.app (.var 0) idT))

private theorem kx : F1.HasKind [] X .star := by
  unfold X target row
  exact .arr (.all (.all (.arr (.all (.all (.arr (.app (.var rfl) (.var rfl))
    (.app (.var rfl) (.var rfl))))) (.app (.var rfl) (.var rfl))))) (.all (.var rfl))
private theorem ky : F1.HasKind [] Y .star := by
  unfold Y target row
  exact .arr (.all (.all (.arr (.all (.all (.arr (.app (.var rfl) (.var rfl))
    (.app (.var rfl) (.var rfl))))) (.app (.var rfl) (.var rfl)))))
    (.all (.arr (.var rfl) (.var rfl)))

-- The live result is H id. H has a constructor as input.
private theorem source : HasType [] [bottom] subject src := by
  have a : Request r [high] (.all .star (target (.var 0))) :=
    .all (.arrow ⟨inferInstance,inferInstance,trivial⟩
      (.app (.var rfl) (.var rfl)) (.app (.var rfl) (.var rfl))
      (.app (.var rfl) (.var rfl)) (.var rfl))
  have prod := F1.Embedding.hasType_embed (ProbeRealization.of_request a)
  have live : HasKind [high] (.app (.var 0) idT) .star := .app (.var rfl) (.abs (.var rfl))
  exact .gen (.inst prod live)

example : ¬ F1.HasKind [] src .star := by
  intro h
  cases h
  exact F1.not_firstKind_order_two inferInstance

private theorem x : HasType [] [src] (.var 0) X := by
  have f := HasType.var (i := 0) (g := [src]) rfl (LocalKinding.proper source)
  have h : HasKind [] (.abs un (.app (.var 0) bottom)) high := .abs (.app (.var rfl) (.all (.var rfl)))
  exact .conv (.inst f h) (.arr .refl (.trans .beta .beta)) (F1.Embedding.hasKind_embed kx)

private theorem y : HasType [] [src] (.var 0) Y := by
  have f := HasType.var (i := 0) (g := [src]) rfl (LocalKinding.proper source)
  have h : HasKind [] (.abs un (.app (.var 0) U)) high :=
    .abs (.app (.var rfl) (.all (.arr (.var rfl) (.var rfl))))
  exact .conv (.inst f h) (.arr .refl (.trans .beta .beta)) (F1.Embedding.hasKind_embed ky)

example : ¬ Conv X Y := by
  intro eq
  have cv : Conv bottom U := (RigidAtoms.conv_arr_parts eq).2
  exact LookupHeads.rigid_not_arrow .var (NormalInversion.all_parts cv).2

theorem lowered : Common 1 subject [X,Y] :=
  ProbeSharing.pair kx ky source (wf (n := 1)) x y

theorem repeated : Common 2 subject [Y,X,Y] := by
  apply lower (by decide) source (wf (n := 1)) (e := [])
  · intro t mem
    simp at mem
    rcases mem with rfl | rfl | rfl <;> first | exact y | exact x
  · intro t mem
    simp at mem
    rcases mem with rfl | rfl | rfl <;> first | exact ky | exact kx

-- Read the two exact requests on the reduct with a trailing argument.
-- The full original term must keep its result U.
theorem restored :
    F1.HasType [] (context 2) (.app (.app (.lam twice) subject) Term.identity) U := by
  have ku : F1.HasKind [] U .star := .all (.arr (.var rfl) (.var rfl))
  have receiver : F1.HasType [] (context 2) (.var 1) bottom := .var rfl (.all (.var rfl))
  have h : BodyReads 2 subject [] [] (.var 2) (.arr X (.arr Y (.arr U U))) [] :=
    .other (by decide) (.inst receiver (.arr kx (.arr ky (.arr ku ku))))
  have args : Reads 2 twice subject [] [Term.identity] U [X,Y] := by
    have one : F1.HasType [] [bottom] subject X := ProbeRealization.at_row (r := r)
      ⟨inferInstance,inferInstance,trivial⟩ (.app (.var rfl) (.var rfl))
      (.app (.var rfl) (.var rfl)) (.app (.var rfl) (.var rfl)) (.all (.var rfl))
    have two : F1.HasType [] [bottom] subject Y := ProbeRealization.at_row (r := r)
      ⟨inferInstance,inferInstance,trivial⟩ (.app (.var rfl) (.var rfl))
      (.app (.var rfl) (.var rfl)) (.app (.var rfl) (.var rfl)) ku
    have a : BodyReads 2 subject [] [] (.var 0) X [X] :=
      .copy (FreeOperand.grow (n := 1) (n' := 2) one (by decide))
    have b : BodyReads 2 subject [] [] (.var 0) Y [Y] :=
      .copy (FreeOperand.grow (n := 1) (n' := 2) two (by decide))
    exact .app (.root (.app (.app h a) b)) (.gen (.lam (.var rfl) (.var rfl (.var rfl))))
  apply ProbeFamilies.restore (d := []) (n := 2) trivial (by decide) args source (wf (n := 1)) (e' := [])
  intro t mem
  simp at mem
  rcases mem with rfl | rfl
  · exact x
  · exact y

#print axioms restored
#print axioms lowered
#print axioms repeated
end ProbeSharingReview
