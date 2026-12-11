import FrontierResearch.Lowering.ProbePrograms

namespace ProbeProgramsReview
open FrontierResearch FrontierResearch.Problem5 FrontierResearch.Problem5.Omega
open FrontierResearch.Lowering DomainProbe ProbeRequests OmegaTrace IdentityClientTraces
open FreeHeadLowering (bottom)

private abbrev un := Kind.arr .star .star
private abbrev high := Kind.arr un .star
private abbrev rowX (x y : Ty) := Ty.arr (.arr (.arr x x) x) y
private abbrev outH :=
  Ty.arr (.app (.var 0) (.abs .star (.var 0))) (.app (.var 0) (.abs .star (.arr (.var 0) (.var 0))))
private abbrev p := Ty.all high (rowX (.var 1) outH)
private abbrev g := [bottom]

-- Under X, quantify over H with the two observations H id and H dup.
private theorem source : HasType [.star] g subject p := by
  have x : F1.HasKind [.star,high,.star] (.var 2) .star := .var rfl
  have raw : Request [] [high,.star] (.all .star (rowX (.var 2) (.var 0))) :=
    .all (.arrow trivial x x x (.var rfl))
  have base := F1.Embedding.hasType_embed (ProbeRealization.of_request raw)
  have live : HasKind [high,.star] outH .star :=
    .arr (.app (.var rfl) (.abs (.var rfl))) (.app (.var rfl) (.abs (.arr (.var rfl) (.var rfl))))
  exact .gen (.inst base live)

private abbrev ans (a : Ty) := Ty.arr a (.arr a a)
private abbrev A := rowX (.var 1) (ans (.var 0))
private abbrev B := rowX (.var 1) (ans (.var 1))
private abbrev C := Ty.arr A (.arr B (.var 0))
private abbrev out := Ty.all .star (.arr C (.var 0))
private abbrev scope := C :: (p :: g).map (Ty.rename Nat.succ)
private abbrev app := Term.app (.lam twoUseBody) subject

-- X remains in scope when generalization introduces Z. The client
-- binds k, then asks the same x for distinct results Z→Z→Z and X→X→X in k x x.
theorem original :
    HasType [.star] g app out ∧ F1.HasType [.star] [bottom] app out := by
  have kp := LocalKinding.proper source
  have wf : ∀ a ∈ g, HasKind [.star] a .star := by
    simpa [g] using (show HasKind [.star] bottom .star from .all (.var rfl))
  have v : F1.HasKind [.star,.star] (.var 1) .star := .var rfl
  have z : F1.HasKind [.star,.star] (.var 0) .star := .var rfl
  have i := F1.HasKind.arr (.arr v v) v
  have a := F1.HasKind.arr i (.arr z (.arr z z))
  have b := F1.HasKind.arr i (.arr v (.arr v v))
  have c := F1.HasKind.arr a (.arr b z)
  have shifted := ProducersSyntax.omega_rename kp (e := [.star,.star]) (r := Nat.succ) (fun pos => pos)
  have x : HasType [.star,.star] scope (.var 1) (p.rename Nat.succ) := .var rfl shifted
  have l : HasKind [.star,.star] (.abs un (.app (.var 0) (.var 1))) high := .abs (.app (.var rfl) (.var rfl))
  have r : HasKind [.star,.star] (.abs un (.app (.var 0) (.var 2))) high := .abs (.app (.var rfl) (.var rfl))
  have left : HasType [.star,.star] scope (.var 1) A :=
    .conv (.inst x l) (.arr .refl (.arr (.trans .beta .beta) (.trans .beta .beta))) (F1.Embedding.hasKind_embed a)
  have right : HasType [.star,.star] scope (.var 1) B :=
    .conv (.inst x r) (.arr .refl (.arr (.trans .beta .beta) (.trans .beta .beta))) (F1.Embedding.hasKind_embed b)
  obtain ⟨u⟩ := trace_iff.mpr left
  obtain ⟨w⟩ := trace_iff.mpr right
  let k := Trace.var (i := 0) (g := scope) rfl (F1.Embedding.hasKind_embed c)
  let client : Trace [.star] (p :: g) twoUseBody out :=
    .gen (.lam (F1.Embedding.hasKind_embed c) (.app (.app k u) w))
  have covered : Covered 0 client [OpenObservations.quantify [.star,.star] A,
      OpenObservations.quantify [.star,.star] B] :=
    .gen (.lam _ c (.app (.app (.var rfl _ (by decide) c) (.use u a)) (.use w b)))
  exact ProbePrograms.program source wf client covered ⟨inferInstance,trivial⟩

#print axioms original
end ProbeProgramsReview
