import FrontierResearch.Lowering.RepeatedOperand
import FrontierResearch.Lowering.RepeatedOperandSupplier

/-! Two fixed first-order declarations cover every genuinely typed source
of the repeated-operand form. Equality and inequality refer to β-conversion. -/
namespace FrontierResearch.Lowering.RepeatedOperandCriterion

open Problem5 Problem5.Omega OpenObservations
open RepeatedOperandSupplier (sourceType)

/-- With properly kinded probes, the two alternatives are necessary and
sufficient at the original type. Neither case assumes a source derivation. -/
theorem source_iff (ha : HasKind d a .star) (hb : HasKind d b .star)
    (hc : HasKind d c .star) (hp : HasKind d p .star) (hq : HasKind d q .star)
    (hx : HasKind d x .star) (hz : HasKind d z .star) :
    HasType d [] (F1.Q010.numeral 1) (sourceType a b c p q x z) ↔
      Conv x z ∨ (Conv a b ∧ ∃ k, HasKind d k Rigid.unary ∧
        Conv (.app k p) x ∧ Conv (.app k q) z) := by
  constructor
  · intro src
    by_cases equal : Conv x z
    · exact .inl equal
    · exact .inr (RepeatedOperand.distinct_outputs (ys := [Rigid.unary]) ha hb equal src)
  · rintro (equal | ⟨align,k,kk,left,right⟩)
    · exact open_prefix (RepeatedOperandSupplier.constant_uniform ha hb hc hp hq hx hz equal).1
    · exact open_prefix (RepeatedOperandSupplier.uniform ha hb hc hp hq hx hz kk align left right).1

/-- Choose one of two closed F₁ declarations before any callers are given.
All the kinding data and any needed nonconstant witness come from the source
itself. Callers may have independently chosen first-order kind contexts. -/
theorem two_fixed (src : HasType [] [] (F1.Q010.numeral 1)
    (quantify outer (sourceType a b c p q x z))) :
    ∃ ty, (ty = ConstantConstructorJoin.declaration ∨ ty = RepeatedOperandSupplier.declaration) ∧
      F1.HasType [] [] (F1.Q010.numeral 1) ty ∧
      ∀ {d t}, F1.FirstContext d → F1.HasKind d t .star →
        HasType d [quantify outer (sourceType a b c p q x z)] (.var 0) t →
        F1.HasType d [ty] (.var 0) t := by
  have openSrc := open_prefix src
  obtain ⟨ha,hb,hc,hp,hq,hx,hz⟩ := RepeatedOperand.source_kinds openSrc
  rcases (source_iff ha hb hc hp hq hx hz).mp openSrc with equal | ⟨align,k,kk,left,right⟩
  · refine ⟨_,.inl rfl,ConstantConstructorJoin.supplier,?_⟩
    intro d t ctx kt use
    exact (RepeatedOperandSupplier.constant_uniform ha hb hc hp hq hx hz equal).2 ctx kt use
  · refine ⟨_,.inr rfl,RepeatedOperandSupplier.supplier,?_⟩
    intro d t ctx kt use
    exact (RepeatedOperandSupplier.uniform ha hb hc hp hq hx hz kk align left right).2 ctx kt use

/-- The distinct-output branch has a genuine closed E source typing. Its
two output probes have different heads, and identity realizes both. -/
theorem unequal_source_control :
    let U := Rigid.unitTy
    let V := Ty.arr U U
    let W := Ty.arr V V
    (¬ Conv U V) ∧ HasType [] [] (F1.Q010.numeral 1) (sourceType U U W U V U V) := by
  dsimp only
  have ku : HasKind [] Rigid.unitTy .star := .all (.arr (.var rfl) (.var rfl))
  have kv := HasKind.arr ku ku
  have kw := HasKind.arr kv kv
  refine ⟨fun eq => NormalInversion.arrow_not_all eq.sym,(source_iff ku ku kw ku kv ku kv).mpr ?_⟩
  exact .inr ⟨.refl, .abs .star (.var 0), .abs (.var rfl), .beta, .beta⟩

end FrontierResearch.Lowering.RepeatedOperandCriterion
