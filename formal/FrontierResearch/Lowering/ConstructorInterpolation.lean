import FrontierResearch.Lowering.FiniteObservationDecoder

namespace FrontierResearch.Lowering.ConstructorInterpolation

open Problem5 Problem5.Omega
open ConversionCore ConversionNormal ConversionKeys
open UnaryProbe FiniteObservationDecoder

/-! Unary interpolation at two closed proper observations. -/

def U : Ty := .all .star (.arr (.var 0) (.var 0))

def V : Ty := .arr U U

theorem U_kind : HasKind [] U .star := by
  exact .all (.arr (.var rfl) (.var rfl))

theorem V_kind : HasKind [] V .star := .arr U_kind U_kind

theorem U_first_kind : F1.HasKind [] U .star := by
  exact .all (.arr (.var rfl) (.var rfl))

theorem V_first_kind : F1.HasKind [] V .star := .arr U_first_kind U_first_kind

/-! The existing observation-decoder lemma is the core obstruction. -/

/-- A closed unary constructor with a universal and an arrow output must be
the identity, regardless of the two observed inputs. -/
theorem mixed_heads_identity {G A B : Ty} (hG : HasKind [] G Finite.unaryKind)
    (hForall : Conv (.app G A) (.all k b))
    (hArrow : Conv (.app G B) (.arr a c)) :
    Conv G (.abs .star (.var 0)) :=
  UnaryProbe.mixed_outputs_identity hG hForall hArrow

/-- The same identity conclusion holds when the two output shapes are supplied
in the opposite order. -/
theorem mixed_heads_identity_reverse {G A B : Ty} (hG : HasKind [] G Finite.unaryKind)
    (hArrow : Conv (.app G A) (.arr a c))
    (hForall : Conv (.app G B) (.all k b)) :
    Conv G (.abs .star (.var 0)) :=
  mixed_heads_identity hG hForall hArrow

/-- Once the constructor is the identity, every input is returned up to
constructor beta-conversion. -/
theorem identity_at {G T : Ty}
    (hG : Conv G (.abs .star (.var 0))) :
    Conv (.app G T) T :=
  (Conv.app hG .refl).trans .beta

/-! Exact interpolation criterion for the mixed-head boundary.  The forward
direction is the genuine obstruction; the reverse direction uses the closed
identity constructor. -/
theorem mixed_head_interpolation_iff {A B : Ty} {k : Kind} {b a c : Ty} :
    (∃ G, HasKind [] G Finite.unaryKind ∧
      Conv (.app G A) (.all k b) ∧ Conv (.app G B) (.arr a c)) ↔
    Conv A (.all k b) ∧ Conv B (.arr a c) := by
  constructor
  · rintro ⟨G, hG, hForall, hArrow⟩
    have hId := mixed_heads_identity hG hForall hArrow
    exact ⟨(identity_at hId).sym.trans hForall,
      (identity_at hId).sym.trans hArrow⟩
  · rintro ⟨hA, hB⟩
    refine ⟨UnaryProbe.idInput, ?_, ?_, ?_⟩
    · exact .abs (.var rfl)
    · exact (Conv.beta (k := .star)).trans hA
    · exact (Conv.beta (k := .star)).trans hB

/-- The symmetric exact criterion covers the arrow-then-universal ordering. -/
theorem mixed_head_interpolation_iff_reverse {A B : Ty} {k : Kind} {b a c : Ty} :
    (∃ G, HasKind [] G Finite.unaryKind ∧
      Conv (.app G A) (.arr a c) ∧ Conv (.app G B) (.all k b)) ↔
    Conv A (.arr a c) ∧ Conv B (.all k b) := by
  constructor
  · rintro ⟨G, hG, hArrow, hForall⟩
    have hId := mixed_heads_identity_reverse hG hArrow hForall
    exact ⟨(identity_at hId).sym.trans hArrow,
      (identity_at hId).sym.trans hForall⟩
  · rintro ⟨hA, hB⟩
    refine ⟨UnaryProbe.idInput, ?_, ?_, ?_⟩
    · exact .abs (.var rfl)
    · exact (Conv.beta (k := .star)).trans hA
    · exact (Conv.beta (k := .star)).trans hB

/-! The proposed swap is impossible even in unrestricted Fω.  The two desired
outputs have opposite heads, so the constructor would have to be identity;
then its value at U cannot have the arrow shape V. -/
theorem no_closed_swap :
    ¬ ∃ G, HasKind [] G Finite.unaryKind ∧
      Conv (.app G U) V ∧ Conv (.app G V) U := by
  rintro ⟨G, hG, hU, hV⟩
  have hId := mixed_heads_identity hG hV hU
  have hAtU : Conv (.app G U) U := identity_at hId
  exact UnaryProbe.arrow_ne_all (hU.sym.trans hAtU)

/-! The same obstruction rules out every first-order witness, by embedding its
kinding and conversion into Fω. -/
theorem no_first_order_swap :
    ¬ ∃ G, F1.HasKind [] G Finite.unaryKind ∧
      F1.Conv [] .star (.app G U) V ∧ F1.Conv [] .star (.app G V) U := by
  rintro ⟨G, hG, hU, hV⟩
  exact no_closed_swap ⟨G, F1.Embedding.hasKind_embed hG,
    F1.Embedding.conv_embed hU, F1.Embedding.conv_embed hV⟩

/-! Basic closed term controls for a function that can ignore any proper
argument and for the proposed operand V → U. The two-test operator whose
binder has unary kind is checked in ConstructorBoundary.swapped_call_impossible. -/
def operatorType : Ty := .all .star (.arr (.var 0) U)

def operandType : Ty := .arr V U

theorem inhabited_controls :
    F1.HasType [] [] (.lam Term.identity) operatorType ∧
      F1.HasType [] [] (.lam Term.identity) operandType := by
  constructor
  · apply F1.HasType.gen
    apply F1.HasType.lam
    · exact F1.HasKind.var (i := 0) rfl
    · exact F1.HasType.gen (.lam (.var rfl) (.var rfl (.var rfl)))
  · exact .lam V_first_kind
      (F1.HasType.gen (.lam (.var rfl) (.var rfl (.var rfl))))

end FrontierResearch.Lowering.ConstructorInterpolation
