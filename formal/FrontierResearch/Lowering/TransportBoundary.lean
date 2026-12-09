import FrontierResearch.Lowering.TransportTrace
import FrontierResearch.Lowering.TransportBoundaryMap

/-! An ordinary type instantiation can expose a second closed observation.
The fixed closed-input translation then assigns a type with no inhabitant
to a closed Fω typing of the identity. -/
namespace FrontierResearch.Lowering.TransportBoundary

open Problem5 Problem5.Omega OmegaTrace TransportShape LocalKinding
open ConversionKeys ConversionNormal LocalProjection TransportTrace

private abbrev u := Rigid.unitTy
private abbrev ident := Conversion.identity
private abbrev constU := Ty.abs .star u

/-- Under the proper variable X, the second input is the unary constant λY.X. -/
def openBody : Ty := .arr (.app (.var 0) ident) (.app (.var 0) (.abs .star (.var 2)))
def openScheme := Ty.all Rigid.high openBody
def domain := Ty.all .star openScheme
def boundBody : Ty := .arr (.app (.var 0) ident) (.app (.var 0) constU)
def range := Ty.all Rigid.high boundBody

theorem open_kind : HasKind [.star] openScheme .star :=
  .all (.arr (.app (.var rfl) (.abs (.var rfl))) (.app (.var rfl) (.abs (.var rfl))))
private theorem uk : HasKind [] u .star := .all (.arr (.var rfl) (.var rfl))
theorem range_kind : HasKind [] range .star :=
  .all (.arr (.app (.var rfl) (.abs (.var rfl)))
    (.app (.var rfl) (.abs (.all (.arr (.var rfl) (.var rfl))))))

/-- One ordinary instantiation of p suffices. The subject is literally λp.p. -/
def trace : Trace [] [] Term.identity (.arr domain range) :=
  .lam (.all open_kind) (.inst (.var rfl (.all open_kind)) uk)

abbrev targetDomain := Ty.all .star Inhabitation.mergedType
abbrev targetRange := Inhabitation.independentType

private theorem norm (h : HasKind d t .star) (normal : isNormal t = true) (R : Reader) :
    translate R h = shape R d t := by
  unfold translate
  rw [key_of_normal _ ((isNormal_iff t).mp normal) .refl]

theorem read_domain (R : Reader) (openMiss : R.read openScheme = none) :
    translate R (.all open_kind) = targetDomain := by
  rw [norm _ rfl]
  change (match R.read domain with
    | some z => z.target
    | none => Ty.all .star (shape R [.star] openScheme)) = _
  rw [show R.read domain = none from read_star R _]
  change Ty.all .star (match R.read openScheme with
    | some z => z.target
    | none => Ty.all .star (shape R [Rigid.high, .star] openBody)) = _
  rw [openMiss]
  rfl

theorem read_range (R : Reader) (ok : R.read range = some z) (target : z.target = targetRange) :
    translate R range_kind = targetRange := by
  rw [norm _ rfl]
  change (match R.read range with
    | some w => w.target
    | none => Ty.all .star (shape R [Rigid.high] boundBody)) = _
  rw [ok]
  exact target

theorem no_target_arrow (m : Term) : ¬ F1.HasType [] [] m (.arr targetDomain targetRange) := by
  intro h
  have argument : F1.HasType [] [] Term.identity targetDomain :=
    .gen (.gen (.lam (.var rfl) (.var rfl (.var rfl))))
  exact Inhabitation.no_closed_independent (.app m Term.identity) (.app h argument)

/-- This conclusion quantifies over every target term, including those that do
not arise by following the source proof. It concerns the specified type. -/
theorem no_translated_inhabitant (R : Reader) (miss : R.read openScheme = none)
    (hit : R.read range = some z) (target : z.target = targetRange) :
    HasType [] [] Term.identity (.arr domain range) ∧
    (∀ m, ¬ F1.HasType [] [] m (translate R (proper trace.typing))) := by
  refine ⟨trace.typing, ?_⟩
  change ∀ m, ¬ F1.HasType [] [] m (translate R (.arr (.all open_kind) range_kind))
  rw [translate_arr R (.all open_kind) range_kind, read_domain R miss, read_range R hit target]
  exact no_target_arrow

/-- Preserving the result alone is possible once the declaration of p may
change. TLCA asks only about the subject. -/
theorem retype_domain : F1.HasType [] [] Term.identity (.arr targetRange targetRange) := by
  have hk : F1.HasKind [] targetRange .star := .all (.all (.arr (.var rfl) (.var rfl)))
  exact .lam hk (.var rfl hk)

end FrontierResearch.Lowering.TransportBoundary
