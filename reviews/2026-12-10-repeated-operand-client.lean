import FrontierResearch

namespace IndependentRepeatedAudit

open FrontierResearch
open FrontierResearch.Problem5
open FrontierResearch.Problem5.Omega
open FrontierResearch.Lowering
open FrontierResearch.Lowering.OpenObservations
open FrontierResearch.Lowering.RepeatedOperandCriterion
open FrontierResearch.Lowering.RepeatedOperandSupplier

private abbrev U : Ty := Rigid.unitTy
private abbrev V : Ty := Ty.arr U U
private abbrev W : Ty := Ty.arr V V

private theorem ku : HasKind [] U .star :=
  .all (.arr (.var rfl) (.var rfl))

private theorem kv : HasKind [] V .star := .arr ku ku
private theorem kw : HasKind [] W .star := .arr kv kv

private theorem fku : F1.HasKind [] U .star :=
  .all (.arr (.var rfl) (.var rfl))

private theorem fkv : F1.HasKind [] V .star := .arr fku fku
private theorem fkw : F1.HasKind [] W .star := .arr fkv fkv

-- The exact positive unequal-output source is checked in the clean archive.
example : HasType [] [] (F1.Q010.numeral 1)
    (sourceType U U W U V U V) :=
  unequal_source_control.2

-- The equal-output branch is checked through the reverse direction.
example : HasType [] [] (F1.Q010.numeral 1)
    (sourceType U V W U V U U) := by
  exact (source_iff ku kv kw ku kv ku ku).mpr (.inl .refl)

-- The source theorem's two fixed declarations can be instantiated and then
-- used on an actual first-order caller. The caller asks for the source type
-- itself, which is first-order because its binders have unary kind.
example :
    ∃ ty, (ty = ConstantConstructorJoin.declaration ∨
      ty = RepeatedOperandSupplier.declaration) ∧
      F1.HasType [] [] (F1.Q010.numeral 1) ty ∧
      F1.HasType [] [ty] (.var 0) (sourceType U U W U V U V) := by
  have src : HasType [] [] (F1.Q010.numeral 1)
      (sourceType U U W U V U V) := unequal_source_control.2
  obtain ⟨ty, branch, hty, serves⟩ :=
    two_fixed (outer := []) (a := U) (b := U) (c := W)
      (p := U) (q := V) (x := U) (z := V) src
  have caller : HasType [] [sourceType U U W U V U V] (.var 0)
      (sourceType U U W U V U V) :=
    .var rfl (LocalKinding.proper src)
  have first_kind : F1.HasKind [] (sourceType U U W U V U V) .star := by
    have shift {t : Ty} (h : F1.HasKind [] t .star) :
        F1.HasKind [Rigid.unary] (t.rename Nat.succ) .star :=
      F1.Boundary.kind_rename h (fun h => h)
    have g : F1.HasKind [Rigid.unary] (.var 0) Rigid.unary := .var rfl
    have pair (a b : Ty) (ha : F1.HasKind [] a .star)
        (hb : F1.HasKind [] b .star) :
        F1.HasKind [Rigid.unary] (ConstantConstructorJoin.pair a b) .star := by
      unfold ConstantConstructorJoin.pair
      exact .arr (.app g (shift ha)) (.app g (shift hb))
    have kop : F1.HasKind [] (ConstantConstructorJoin.op U U U V) .star := by
      unfold ConstantConstructorJoin.op
      exact .all (.arr (pair U U fku fku) (pair U V fku fkv))
    have karg : F1.HasKind [] (ConstantConstructorJoin.arg W W) .star := by
      unfold ConstantConstructorJoin.arg
      exact .all (pair W W fkw fkw)
    unfold RepeatedOperandSupplier.sourceType
    exact .arr kop (.arr karg (.arr fku fkv))
  exact ⟨ty, branch, hty,
    serves (show F1.FirstContext [] from trivial) first_kind caller⟩

-- Both independently inhabited operands and the proposed U -> V result exist,
-- while the combined exact source type is rejected.
example :
    let U := Rigid.unitTy
    let V := Ty.arr U U
    let W := Ty.arr V V
    F1.HasType [] [] Term.identity
        (ConstantConstructorJoin.op U V U V) ∧
      F1.HasType [] [] Term.identity
        (ConstantConstructorJoin.arg W W) ∧
      F1.HasType [] [] (.lam Term.identity) (.arr U V) ∧
      ¬ HasType [] [] (F1.Q010.numeral 1)
        (.arr (ConstantConstructorJoin.op U V U V)
          (.arr (ConstantConstructorJoin.arg W W) (.arr U V))) :=
  RepeatedOperand.independently_inhabited_rejection

-- The order-two collision control is present, and its constant input is
-- visibly polymorphic, so it does not settle the monomorphic #4 fragment.
example :
    ∃ h i c dup, HasKind [] h Rigid.high ∧ HasKind [] i Rigid.unary ∧
      HasKind [] c Rigid.unary ∧ HasKind [] dup Rigid.unary ∧ ¬ Conv i c ∧
      Conv (.app h i) (.app h c) ∧ ¬ Conv (.app h i) (.app h dup) :=
  UnaryRigidity.order_two_control

end IndependentRepeatedAudit
