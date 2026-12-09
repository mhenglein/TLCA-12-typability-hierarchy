import FrontierResearch.Lowering.LocalGrowth

/-! A single local target variable cannot distinguish H I from H D when
F I reduces to U and F D reduces to U → U. Two quantifiers repair the same
source term at its exact closed instance. -/
namespace FrontierResearch.Lowering.LocalConflict

open Problem5 Problem5.Omega LocalKinding LocalProjection LocalTrace LocalClasses
open ConversionKeys ConversionNormal OmegaTrace

private abbrev u := Rigid.unitTy
private abbrev doubled := Ty.arr u u
private abbrev obs (n : Nat) := Ty.app (.var 0) (GrowingObservations.input n)
def body : Ty := .arr (obs 0) (.arr (obs 1) (obs 0))
def inspect : Ty := .abs Rigid.unary (.app (.var 0) u)
def result : Ty := .arr u (.arr doubled u)

private theorem uk : F1.HasKind d u .star := .all (.arr (.var rfl) (.var rfl))
private theorem unorm : BetaNormal u := .all (.arr .var .var)
private theorem obsk (n : Nat) : HasKind [Rigid.high] (obs n) .star :=
  .app (.var rfl) (GrowingObservations.input_kind n)
theorem body_kind : HasKind [Rigid.high] body .star := .arr (obsk 0) (.arr (obsk 1) (obsk 0))
theorem inspect_kind : HasKind [] inspect Rigid.high :=
  .abs (.app (.var rfl) (F1.Embedding.hasKind_embed uk))
private theorem result_kind : F1.HasKind [] result .star := .arr uk (.arr (.arr uk uk) uk)
private theorem result_normal : BetaNormal result := .arr unorm (.arr (.arr unorm unorm) unorm)

def trace : Trace [] [] Term.kestrel (instantiate body inspect) :=
  .inst (.gen (.lam (obsk 0) (.lam (obsk 1) (.var rfl (obsk 0))))) inspect_kind

private theorem inspect_outputs : Conv (instantiate body inspect) result := by
  have l : Conv (.app inspect (GrowingObservations.input 0)) u :=
    Conv.beta.trans (Conv.beta (k := .star))
  have r : Conv (.app inspect (GrowingObservations.input 1)) doubled :=
    Conv.beta.trans (Conv.beta (k := .star))
  exact .arr l (.arr r l)

private theorem projected_body :
    project body_kind = .arr (.var 0) (.arr (.var 0) (.var 0)) := by
  change project (HasKind.arr (obsk 0) (HasKind.arr (obsk 1) (obsk 0))) = _
  rw [project_arr (obsk 0) (HasKind.arr (obsk 1) (obsk 0)), project_arr (obsk 1) (obsk 0), project_head (GrowingObservations.input_kind 0),
    project_head (GrowingObservations.input_kind 1)]

private theorem projected_result : project (kind_inst body_kind inspect_kind) = result := by
  rw [project_conv _ (F1.Embedding.hasKind_embed result_kind) inspect_outputs, project_first result_kind,
    key_of_normal _ result_normal .refl]

/-- Every possible first-order witness fails, including witnesses that
contain constructor redexes. -/
theorem no_single_witness (hw : F1.HasKind [] w .star) :
    ¬ Conv (instantiate (project body_kind) w) (project (kind_inst body_kind inspect_kind)) := by
  rw [projected_body, projected_result]
  change ¬ Conv (.arr w (.arr w w)) result
  intro eq
  let h := F1.Embedding.hasKind_embed hw
  have clash := (key_eq_iff (.arr h (.arr h h)) (F1.Embedding.hasKind_embed result_kind)).mpr eq
  rw [key_arr h (HasKind.arr h h), key_arr h h, key_of_normal _ result_normal .refl] at clash
  change Ty.arr _ (.arr _ _) = .arr u (.arr doubled u) at clash
  obtain ⟨e1, e⟩ := Ty.arr.inj clash
  have e2 := (Ty.arr.inj e).1
  cases e1.symm.trans e2

theorem rejects : accepts trace = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  have atStep := (Bool.and_eq_true_iff.mp h).2
  rcases (stepOK_iff body_kind inspect_kind).mp atStep with ⟨w, hw, eq⟩ | eq
  · exact no_single_witness hw (eq ▸ Conv.refl)
  · exact no_single_witness (project_kind inspect_kind) eq

/-- Replay the same two introductions and two independent target choices.
The closed target type is also the source instance's β-normal form. -/
theorem two_witnesses :
    HasType [] [] Term.kestrel result ∧ F1.HasType [] [] Term.kestrel result := by
  have intro : F1.HasType [] [] Term.kestrel (.all .star (.all .star
      (.arr (.var 1) (.arr (.var 0) (.var 1))))) :=
    .gen (.gen (.lam (.var rfl) (.lam (.var rfl) (.var rfl (.var rfl)))))
  have first := F1.HasType.inst intro (uk (d := []))
  exact ⟨.conv trace.typing inspect_outputs (F1.Embedding.hasKind_embed result_kind),
    .inst first (F1.HasKind.arr uk uk)⟩

end FrontierResearch.Lowering.LocalConflict
