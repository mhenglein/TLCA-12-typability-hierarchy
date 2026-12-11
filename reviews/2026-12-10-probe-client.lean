import FrontierResearch.Lowering.IndependentProbeProgram
import FrontierResearch.Lowering.LeibnizOperand
import FrontierResearch.Lowering.ProbeFactor
import FrontierResearch.Lowering.ProbeExtensionality
import FrontierResearch.Lowering.ProbeAgreement

namespace IndependentAudit
open FrontierResearch
open FrontierResearch.Lowering
open Problem5 Problem5.Omega
open ConstructorExamples (U V W square)
open IndependentProbes

private theorem ctxU : HasKind [Rigid.unary] U .star :=
  .all (.arr (.var rfl) (.var rfl))

private theorem ctxV : HasKind [Rigid.unary] V .star := .arr ctxU ctxU

private theorem closedU : HasKind [] U .star :=
  .all (.arr (.var rfl) (.var rfl))

private theorem closedV : HasKind [] V .star := .arr closedU closedU

private theorem closedW : HasKind [] W .star := .arr closedV closedV

private def constU : Ty := .abs .star U

private theorem constU_kind : HasKind [] constU Rigid.unary :=
  .abs (.all (.arr (.var rfl) (.var rfl)))

private theorem constU_at (t : Ty) : Conv (.app constU t) U := .beta

private theorem ctxId : HasKind [Rigid.unary] UnaryProbe.idInput Rigid.unary :=
  .abs (.var rfl)

private theorem apartUV : ¬ Conv U V := by
  intro h
  exact NormalInversion.arrow_not_all h.sym

-- This uses a nonempty ambient kind context and asks for an observation
-- after the two probes. Both constructor terms are closed, but the context
-- itself is genuinely present in the judgment.
theorem nonvacuous_two_samples :
    Conv (.app UnaryProbe.idInput V) (.app UnaryProbe.idInput V) :=
  ProbeExtensionality.two_samples ctxId ctxId ctxU ctxV ctxV apartUV .refl .refl

theorem collision_control : Conv (.app constU U) (.app constU W) :=
  UnaryRigidity.collision_forces_constant constU_kind closedU closedV apartUV
    (constU_at U |>.trans (constU_at V).sym) U W

-- The same raw factorization is tested below a type binder. The distinguished
-- outer variable is index one in the binder body. The two equations are
-- literal equalities, and the outputs are distinct.
private def scopedProbe : Ty :=
  .all .star (.arr (.var 1) (.var 1))

private theorem scopedProbe_kind : HasKind [.star] scopedProbe .star :=
  .all (.arr (.var rfl) (.var rfl))

theorem binder_factor :
    (∃ K, HasKind [] K Rigid.unary ∧
      Conv (.app K U) U ∧ Conv (.app K V) V) ∨
    (∃ K, HasKind [] K Rigid.unary ∧
      Conv (.app K U) U ∧ Conv (.app K V) V) := by
  have raw :=
    ProbeFactor.weak_factor
      (p := scopedProbe) (q := scopedProbe)
      scopedProbe_kind scopedProbe_kind closedU closedV closedU closedV
      rfl rfl
      (by decide : instantiate scopedProbe U ≠ instantiate scopedProbe V)
  exact raw

-- The orientation theorem has both a forward and backward closed witness.
theorem both_orientations :
    HasType [] [] (F1.Q010.numeral 1)
        (IndependentProbes.source U V (square U) (square V) U V
          (square U) (square V)) ∧
    HasType [] [] (F1.Q010.numeral 1)
        (IndependentProbes.source (square U) (square V) U V
          (square U) (square V) (square U) (square V)) :=
  ⟨IndependentProbeExamples.strict_orientations.1,
   IndependentProbeExamples.strict_orientations.2.1⟩

-- The negative swap is checked in unrestricted Fω, and therefore also
-- rules out a first-order witness.
theorem no_swapped_first_order :
    ¬ ∃ k, F1.HasKind [] k Rigid.unary ∧
      F1.Conv [] .star (.app k V) U ∧
      F1.Conv [] .star (.app k W) V :=
  by
    rintro ⟨k, hk, hV, hW⟩
    exact IndependentProbeExamples.strict_orientations.2.2.2
      ⟨k, F1.Embedding.hasKind_embed hk,
       F1.Embedding.conv_embed hV, F1.Embedding.conv_embed hW⟩

-- The normal-form operand theorem is used in an open context. It does not
-- assert the unrestricted normalisation theorem; it assumes the supplied
-- subject has redex count zero.
theorem normal_operand_context :
    HasType [Rigid.unary] [] Term.identity
        (ConstantConstructorJoin.arg U V) ↔
    (Term.identity = Term.identity ∧ Conv U V) :=
  LeibnizOperand.normal_iff (m := Term.identity) ctxU ctxV (by decide)

theorem normal_reduct_identity :
    Term.identity = Term.identity ∧ Conv U U :=
  LeibnizOperand.of_normal_reduct
    (source := (LeibnizOperand.identity_iff (ctx := [])
      closedU closedU).mpr .refl)
    closedU closedU (.refl _) (by decide)

#check ProbeAgreement.graphs
#check ProbeExtensionality.two_samples
#check ProbeFactor.weak_factor
#check IndependentProbeLowering.three_fixed
#check LeibnizOperand.normal_iff
#check LeibnizOperand.of_normal_reduct
#print axioms ProbeAgreement.graphs
#print axioms ProbeExtensionality.two_samples
#print axioms ProbeFactor.weak_factor
#print axioms IndependentProbeLowering.three_fixed
#print axioms LeibnizOperand.normal_iff

end IndependentAudit
