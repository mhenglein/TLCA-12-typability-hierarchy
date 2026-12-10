import FrontierResearch.Lowering.MonomorphicRigidity
import FrontierResearch.Lowering.ConstructorSource

/-! An inhabited higher-order declaration and an inhabited target, with
an impossible variable lookup at three closed monomorphic arguments. -/
namespace FrontierResearch.Lowering.MonomorphicCollision
open Problem5 Problem5.Omega
open MonomorphicObservation (ForallFree)
open UnaryProbe (idInput arrowInput)

private abbrev U := Rigid.unitTy
private abbrev V := Ty.arr U U
private abbrev triple := Ty.abs .star (.arr (.var 0) (.arr (.var 0) (.var 0)))
private abbrev atInput (g : Ty) := Ty.app (.var 0) g
private def result (a b c : Ty) := Ty.arr a (.arr b (.arr c a))
def scheme := Ty.all Rigid.high (result (atInput idInput) (atInput arrowInput) (atInput triple))
private abbrev firstOfThree := Term.lam (.lam (.lam (.var 2)))

private theorem result_kind (ka : HasKind ctx a .star) (kb : HasKind ctx b .star)
    (kc : HasKind ctx c .star) : HasKind ctx (result a b c) .star := .arr ka (.arr kb (.arr kc ka))

private theorem tests :
    HasKind ctx idInput Rigid.unary ∧ HasKind ctx arrowInput Rigid.unary ∧ HasKind ctx triple Rigid.unary :=
  ⟨.abs (.var rfl),.abs (.arr (.var rfl) (.var rfl)),.abs (.arr (.var rfl) (.arr (.var rfl) (.var rfl)))⟩

private theorem at_high :
    HasKind [Rigid.high] (atInput idInput) .star ∧ HasKind [Rigid.high] (atInput arrowInput) .star ∧
      HasKind [Rigid.high] (atInput triple) .star := by
  have h : HasKind [Rigid.high] (.var 0) Rigid.high := .var rfl
  exact ⟨.app h tests.1, .app h tests.2.1, .app h tests.2.2⟩

theorem source : HasType [] [] firstOfThree scheme :=
  .gen (.lam at_high.1 (.lam at_high.2.1 (.lam at_high.2.2 (.var rfl at_high.1))))

private theorem first_result (ka : F1.HasKind [] a .star) (kb : F1.HasKind [] b .star)
    (kc : F1.HasKind [] c .star) : F1.HasType [] [] firstOfThree (result a b c) :=
  .lam ka (.lam kb (.lam kc (.var rfl ka)))

private theorem ku : F1.HasKind [] U .star := .all (.arr (.var rfl) (.var rfl))

/-- The constant high constructor supplies a genuine equal-output caller. -/
theorem equal_caller : HasType [] [scheme] (.var 0) (result U U U) := by
  let h := Ty.abs Rigid.unary U
  have kh : HasKind [] h Rigid.high := .abs (ProducersSyntax.omega_closed (F1.Embedding.hasKind_embed ku))
  have call := HasType.inst (HasType.var (i := 0) (g := [scheme]) rfl (LocalKinding.proper source)) kh
  exact .conv call (.arr .beta (.arr .beta (.arr .beta .beta))) (result_kind
    (F1.Embedding.hasKind_embed ku) (F1.Embedding.hasKind_embed ku) (F1.Embedding.hasKind_embed ku))

private theorem id_ne_dup : ¬ Conv idInput arrowInput := by
  intro eq
  exact (by decide : idInput ≠ arrowInput)
    (ObserverPairs.same_normal (.abs .var) (.abs (.arr .var .var)) eq)

/-- The raw projection itself inhabits both types. Looking up the high
declaration at the unequal third output would require a selective collision. -/
theorem rejected_caller :
    HasType [] [] firstOfThree scheme ∧ F1.HasType [] [] firstOfThree (result U U V) ∧
      ¬ HasType [] [scheme] (.var 0) (result U U V) := by
  refine ⟨source,first_result ku ku (.arr ku ku),?_⟩
  intro lookup
  obtain ⟨vs,args,atI,tail⟩ := ConstructorSource.read_operator
    (ks := [Rigid.high]) (dom := atInput idInput)
    (cod := .arr (atInput arrowInput) (.arr (atInput triple) (atInput idInput)))
    (i := 0) (by rfl) lookup
  cases args with
  | cons hk rest =>
    cases rest
    rename_i h
    obtain ⟨atD,later⟩ := RigidAtoms.conv_arr_parts tail
    obtain ⟨atT,_⟩ := RigidAtoms.conv_arr_parts later
    change Conv (.app h idInput) U at atI
    change Conv (.app h arrowInput) U at atD
    change Conv (.app h triple) V at atT
    have allEqual := MonomorphicRigidity.collision_forces_constant hk tests.1 tests.2.1
      (show ForallFree idInput from trivial) (show ForallFree arrowInput from ⟨trivial,trivial⟩)
      id_ne_dup (atI.trans atD.sym) triple idInput
    exact NormalInversion.arrow_not_all (atT.sym.trans (allEqual.trans atI))

end FrontierResearch.Lowering.MonomorphicCollision
