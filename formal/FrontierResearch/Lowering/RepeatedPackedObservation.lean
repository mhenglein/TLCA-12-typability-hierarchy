import FrontierResearch.Lowering.PackedObservationFamily
import FrontierResearch.Lowering.ProbeExtensionality

/-! A three-row boundary for a repeated packed observation.

The higher-order observer is

`H F = F U → F U`, where `U = ∀X. X → X`.

With the storage point fixed to `S = U → U`, the first-order identity
decoder succeeds for the two rows `I` and `Δ`, because `I S = H I = S` and
`Δ S = H Δ = S → S`.  A third monomorphic row
`T = λX. X → (X → X)` breaks this coincidence.  Two successful rows force
any closed decoder to agree with the identity at every proper input, while
`T S` is not convertible to `(T U) → (T U)`.
-/
namespace FrontierResearch.Lowering.RepeatedPackedObservation

open Problem5 Problem5.Omega
open GenericInterfaceSelectors PackedObservationFamily
open MonomorphicObservation ObserverPairs
open UnaryProbe (idInput arrowInput)

private abbrev U : Ty := Rigid.unitTy
private abbrev S : Ty := Ty.arr U U
private abbrev T : Ty := Ty.abs .star (.arr (.var 0) (.arr (.var 0) (.var 0)))
private abbrev targets : Targets :=
  .cons .star (.arr (.var 0) (.var 0)) (.last .star (.arr (.var 0) (.var 0)))
private abbrev H : Ty := observer targets
private abbrev atS : Fin 1 → Ty := fun _ => S
private abbrev atU : Fin 1 → Ty := fun _ => U

private theorem u_kind : HasKind [] U .star :=
  .all (.arr (.var rfl) (.var rfl))

private theorem s_kind : HasKind [] S .star := .arr u_kind u_kind

private theorem ss_kind : HasKind [] (Ty.arr S S) .star := .arr s_kind s_kind

private theorem t_kind : HasKind [] T Rigid.unary := by
  exact .abs (.arr (.var rfl) (.arr (.var rfl) (.var rfl)))

private theorem ts_kind : HasKind [] (.app T S) .star := .app t_kind s_kind

private theorem id_kind : HasKind [] idInput Rigid.unary := .abs (.var rfl)

private theorem id_first_kind : F1.HasKind [] idInput (arrows 1 .star) :=
  .abs (.var rfl)

private theorem observer_equation (f : Ty) :
    Conv (.app H f) (.arr (.app f U) (.app f U)) := by
  simpa [H, targets, U, Rigid.unitTy, Targets.pack] using (observer_at targets f)

private theorem storage_does_not_cover_U : ¬ Conv S U := by
  exact UnaryProbe.arrow_ne_all

private theorem storage_rows_are_distinct : ¬ Conv S (.arr S S) := by
  intro eq
  have ns : ConversionNormal.BetaNormal S := .arr unitInput_normal unitInput_normal
  have nss : ConversionNormal.BetaNormal (.arr S S) := .arr ns ns
  have same : S = .arr S S := ObserverPairs.same_normal ns nss eq
  have heads := Ty.arr.inj same
  exact storage_does_not_cover_U (heads.2 ▸ Conv.refl)

private theorem triple_storage_is_not_observer_output :
    ¬ Conv (.app T S) (.arr (.app T U) (.app T U)) := by
  intro eq
  have tS : Conv (.app T S) (.arr S (.arr S S)) := by
    exact .beta
  have tU : Conv (.app T U) (.arr U (.arr U U)) := by
    exact .beta
  have leftNormal : ConversionNormal.BetaNormal (.arr S (.arr S S)) :=
    .arr ns (.arr ns ns)
  have innerNormal : ConversionNormal.BetaNormal (.arr U (.arr U U)) :=
    .arr unitInput_normal ns
  have rightNormal :
      ConversionNormal.BetaNormal
        (.arr (.arr U (.arr U U)) (.arr U (.arr U U))) :=
    .arr innerNormal innerNormal
  have normalEq :
      Conv (.arr S (.arr S S))
        (.arr (.arr U (.arr U U)) (.arr U (.arr U U))) :=
    tS.sym.trans (eq.trans (.arr tU tU))
  have same := ObserverPairs.same_normal leftNormal rightNormal normalEq
  have domain := (Ty.arr.inj same).1
  have codomain := (Ty.arr.inj domain).2
  exact storage_does_not_cover_U (codomain ▸ Conv.refl)
where
  ns : ConversionNormal.BetaNormal S := .arr unitInput_normal unitInput_normal

/-- The fixed storage point is not the universal point inspected by `H`. -/
theorem storage_point_not_U : ¬ Conv S U := storage_does_not_cover_U

/-- The identity decoder works at the fixed point for both `I` and `Δ`. -/
theorem identity_decoder_two_rows :
    F1.HasKind [] idInput (arrows 1 .star) ∧
      Reads idInput atS targets idInput ∧
      Reads idInput atS targets arrowInput := by
  refine ⟨id_first_kind, ?_, ?_⟩
  · change Conv (.app idInput (.app idInput S)) (.app H idInput)
    have left₁ : Conv (.app idInput (.app idInput S)) (.app idInput S) := .beta
    have left₂ : Conv (.app idInput S) S := .beta
    exact (left₁.trans left₂).trans
      ((observer_equation idInput).trans (.arr .beta .beta)).sym
  · change Conv (.app idInput (.app arrowInput S)) (.app H arrowInput)
    have left₁ : Conv (.app idInput (.app arrowInput S)) (.app arrowInput S) := .beta
    have left₂ : Conv (.app arrowInput S) (.arr S S) := .beta
    exact (left₁.trans left₂).trans
      ((observer_equation arrowInput).trans (.arr .beta .beta)).sym

/-- Three monomorphic rows cannot share one closed unary decoder at `S`. -/
theorem no_three_row_decoder :
    ¬ ∃ d, HasKind [] d (arrows 1 .star) ∧
      Reads d atS targets idInput ∧
      Reads d atS targets arrowInput ∧
      Reads d atS targets T := by
  rintro ⟨d, kd, rowI, rowDelta, rowT⟩
  have firstKind : HasKind [] d Rigid.unary := kd
  have first : Conv (.app d S) (.app idInput S) := by
    have row : Conv (.app d S) S := by
      change Conv (.app d (.app idInput S)) (.app H idInput) at rowI
      have beta : Conv (.app idInput S) S := .beta
      have output : Conv (.app H idInput) S :=
        (observer_equation idInput).trans (.arr .beta .beta)
      have drop : Conv (.app d (.app idInput S)) (.app d S) :=
        .app (.refl : Conv d d) beta
      exact drop.sym.trans
        (rowI.trans output)
    exact row.trans (show Conv (.app idInput S) S from .beta).sym
  have second : Conv (.app d (.arr S S)) (.app idInput (.arr S S)) := by
    have row : Conv (.app d (.arr S S)) (.arr S S) := by
      change Conv (.app d (.app arrowInput S)) (.app H arrowInput) at rowDelta
      have beta : Conv (.app arrowInput S) (.arr S S) := .beta
      have output : Conv (.app H arrowInput) (.arr S S) :=
        (observer_equation arrowInput).trans (.arr .beta .beta)
      have drop : Conv (.app d (.app arrowInput S)) (.app d (.arr S S)) :=
        .app (.refl : Conv d d) beta
      exact drop.sym.trans
        (rowDelta.trans output)
    exact row.trans (show Conv (.app idInput (.arr S S)) (.arr S S) from .beta).sym
  have allInputs : ∀ t, HasKind [] t .star → Conv (.app d t) (.app idInput t) := by
    intro t kt
    exact ProbeExtensionality.two_samples firstKind id_kind s_kind ss_kind kt
      storage_rows_are_distinct first second
  have atTriple : Conv (.app d (.app T S)) (.app idInput (.app T S)) :=
    allInputs (.app T S) ts_kind
  have dAtTriple : Conv (.app d (.app T S)) (.app T S) :=
    atTriple.trans Conv.beta
  have targetAtTriple : Conv (.app T S) (.arr (.app T U) (.app T U)) :=
    dAtTriple.sym.trans (rowT.trans (observer_equation T))
  exact triple_storage_is_not_observer_output targetAtTriple

/-- If the storage point itself is `U`, the packed decoder exists for every
constructor.  This is the positive control supplied by `all_of_cover`. -/
theorem universal_storage_control :
    ∃ d, F1.HasKind [] d (arrows 1 .star) ∧
      ∀ f, Reads d atU targets f := by
  apply all_of_cover
  intro t ht
  simp [Targets.types] at ht
  subst t
  exact ⟨0, Conv.refl⟩

end FrontierResearch.Lowering.RepeatedPackedObservation
