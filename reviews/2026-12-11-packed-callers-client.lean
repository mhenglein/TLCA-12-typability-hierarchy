import FrontierResearch.Lowering.PackedCallers

namespace ExternalPackedCallersAudit

open FrontierResearch
open FrontierResearch.Problem5
open FrontierResearch.Problem5.Omega
open FrontierResearch.Lowering
open FrontierResearch.Lowering.PackedObservationFamily
open FrontierResearch.Lowering.PackedCallers
open FrontierResearch.Lowering.IndependentProbeExamples (scheme original)
open FrontierResearch.Lowering.IndependentProbes (source)
open FrontierResearch.Lowering.UnaryProbe (idInput arrowInput)

private abbrev sq (t : Ty) : Ty := .arr t t

-- The request has the source's eight arguments in the intended order:
-- a,b are the identity/duplication packs; c,d are their squares;
-- p,q repeat a,b; x,z repeat their squares.
example (ts : Targets) :
    request ts =
      source (ts.pack id) (ts.pack sq)
        (sq (ts.pack id)) (sq (ts.pack sq))
        (ts.pack id) (ts.pack sq)
        (sq (ts.pack id)) (sq (ts.pack sq)) := by
  rfl

-- The original high lookup and the target F1 lookup are at exactly the same
-- request, with no reduction of the raw source term.
example (ts : Targets) (ok : ∀ t ∈ ts.types, F1.HasKind [] t .star) :
    HasType [] [scheme] (.var 0)
        (source (ts.pack id) (ts.pack sq)
          (sq (ts.pack id)) (sq (ts.pack sq))
          (ts.pack id) (ts.pack sq)
          (sq (ts.pack id)) (sq (ts.pack sq))) := by
  simpa only [request, sq] using (caller ts ok)

-- The requested closed source type is itself inhabited by the original raw
-- numeral-one term.  This replay makes the q-order and all six lookup
-- equations explicit, rather than relying only on the imported caller lemma.
theorem request_source (ts : Targets)
    (ok : ∀ t ∈ ts.types, F1.HasKind [] t .star) :
    HasType [] [] (F1.Q010.numeral 1) (request ts) := by
  obtain ⟨p, hp, uses⟩ := all_callers
  have krF : F1.HasKind [] (request ts) .star :=
    F1.Boundary.typing_is_proper (uses ts ok).2
  have kr : HasKind [] (request ts) .star :=
    F1.Embedding.hasKind_embed krF
  have ks : HasKind [] (source (ts.pack id) (ts.pack sq)
      (sq (ts.pack id)) (sq (ts.pack sq))
      (ts.pack id) (ts.pack sq)
      (sq (ts.pack id)) (sq (ts.pack sq))) .star := by
    simpa [request, sq] using kr
  have hmatch : IndependentProbes.Matches [] (ts.pack id) (ts.pack sq)
      (sq (ts.pack id)) (sq (ts.pack sq))
      (ts.pack id) (ts.pack sq)
      (sq (ts.pack id)) (sq (ts.pack sq)) := by
    have kid : HasKind [] idInput Rigid.unary :=
      .abs (.var rfl)
    have kdup : HasKind [] arrowInput Rigid.unary :=
      .abs (.arr (.var rfl) (.var rfl))
    refine ⟨arrowInput, idInput, kdup, kid, ?_, ?_, .beta, .beta⟩
    · exact
        (show Conv (.app arrowInput (ts.pack id)) (sq (ts.pack id)) from .beta).trans
          (show Conv (.app idInput (sq (ts.pack id))) (sq (ts.pack id)) from .beta).sym
    · exact
        (show Conv (.app arrowInput (ts.pack sq)) (sq (ts.pack sq)) from .beta).trans
          (show Conv (.app idInput (sq (ts.pack sq))) (sq (ts.pack sq)) from .beta).sym
  have typed := (IndependentProbes.source_iff ks).mpr hmatch
  simpa [request, sq] using typed

-- A concrete width-three witness: all three leaves are closed and inhabited,
-- the observer is well-kinded, the high lookup and one F1 lookup coexist, and
-- every two-row decoder needs at least three coordinates.
theorem width_three :
    ∃ ts : Targets,
      ts.types.length = 3 ∧
      (∀ u ∈ ts.types, F1.HasType [] [] Term.identity u) ∧
      HasKind [] (observer ts) Rigid.high ∧
      (HasType [] [scheme] (.var 0) (request ts)) ∧
      (∃ p, F1.HasType [] [] (F1.Q010.numeral 1) p ∧
        F1.HasType [] [p] (.var 0) (request ts)) ∧
      (∀ {n} (ps : Fin n → Ty) {d},
        HasKind [] d (GenericInterfaceSelectors.arrows n .star) →
        Reads d ps ts idInput →
        Reads d ps ts arrowInput →
        3 ≤ n) := by
  obtain ⟨ts, len, apart, inh, obs⟩ := inhabited_targets 2
  have ok : ∀ t ∈ ts.types, F1.HasKind [] t .star := by
    intro t mem
    exact F1.Boundary.typing_is_proper (inh t mem)
  have high := caller ts ok
  obtain ⟨p, hp, all⟩ := all_callers
  have low := (all ts ok).2
  refine ⟨ts, ?_, inh, obs, high, ⟨p, hp, low⟩, ?_⟩
  · simpa using len
  · intro n ps d kd l r
    have h := (minimum_points ts apart).1 ps kd l r
    omega

-- Repeated universal leaves show why the Pairwise non-convertibility
-- hypothesis is necessary for the exact lower bound.
private def duplicate : Targets :=
  .cons .star (.arr (.var 0) (.var 0))
    (.last .star (.arr (.var 0) (.var 0)))

private def onePoint : Fin 1 → Ty := fun _ => Rigid.unitTy

private theorem duplicate_cover : Covers onePoint duplicate := by
  intro t mem
  have same : t = Rigid.unitTy := by
    simpa [duplicate, Targets.types, Rigid.unitTy] using mem
  exact ⟨0, same.symm ▸ .refl⟩

theorem duplicate_has_one_decoder :
    ∃ d, F1.HasKind [] d (GenericInterfaceSelectors.arrows 1 .star) ∧
      Reads d onePoint duplicate idInput ∧
      Reads d onePoint duplicate arrowInput := by
  obtain ⟨d, kd, run⟩ :=
    all_of_cover (ps := onePoint) (ts := duplicate) duplicate_cover
  exact ⟨d, kd, run idInput, run arrowInput⟩

theorem duplicate_not_pairwise :
    ¬ duplicate.types.Pairwise (fun a b => ¬ Conv a b) := by
  intro h
  have bad := (List.pairwise_cons.mp h).1 _ (.head _)
  exact bad .refl

-- The unbounded theorem is a single declaration chosen before m, ts, points,
-- and decoder; its lower-bound quantifier ranges over arbitrary n, points,
-- and closed Fomega d, but only for the two specified rows.
#check PackedCallers.unbounded
#check PackedObservationFamily.minimum_points
#check PackedObservationFamily.inhabited_targets
#print axioms width_three
#print axioms duplicate_has_one_decoder
#print axioms request_source
#print axioms PackedCallers.caller
#print axioms PackedCallers.all_callers
#print axioms PackedCallers.unbounded
#print axioms PackedCallers.unbounded

end ExternalPackedCallersAudit
