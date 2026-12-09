import FrontierResearch.Lowering.ProducersReadback

/-! An intermediate observation can disappear from the source conclusion.
Two complete typings of one program compare the extra slot with the table
read from the conclusion. -/
namespace FrontierResearch.Lowering.HiddenObservation

open Problem5 Problem5.Omega
open ProducersSyntax Producers ProducersExamples

/-- The term is λx.(λc.q x)(λy.q y) in a context containing q. -/
def body : Term := .lam (.app (.lam (.app (.var 2) (.var 1))) (.lam (.app (.var 2) (.var 0))))

def result (b : Binder) (i : Fin b.count) : Code w :=
  .all b (.arr (.var (.here i)) (.var (.here i)))

/-- The two occurrences of the same q are instantiated at i and j.
Only i occurs in the final type of the body. -/
theorem at_two_slots (b : Binder) (i j : Fin b.count) :
    Deriv (w := []) [unitCode] body (result b i) := by
  apply Deriv.gen
  apply Deriv.lam
  let x : Code [b] := .var (.here i)
  let y : Code [b] := .var (.here j)
  refine Deriv.app (a := .arr y y) (.lam ?_) (.lam ?_)
  · have q : Deriv [.arr y y, x, unitCode] (.var 2) unitCode := .var rfl
    exact .app (.inst q (ordinary x)) (.var rfl)
  · have q : Deriv [y, x, unitCode] (.var 2) unitCode := .var rfl
    exact .app (.inst q (ordinary y)) (.var rfl)

def program : Term := .lam body
def wide : Ty := .all .star Rigid.unitTy

/-- Source declarations coincide definitionally. The derivation using H D
internally adds a vacuous outer Y to its F₁ result. -/
theorem same_source_two_targets :
    HasType [] [] program (.arr Rigid.unitTy Representability.quantified) ∧
    F1.HasType [] [] program (.arr Rigid.unitTy wide) ∧
    F1.HasType [] [] program (.arr Rigid.unitTy Rigid.unitTy) := by
  have two := (Deriv.lam (at_two_slots twoInputs 0 1)).both
  have one := (Deriv.lam (at_two_slots atIdentity 0 0)).both
  exact ⟨two.1, two.2, one.2⟩

/-- The differing quantified results cannot be reconciled by β-conversion. -/
theorem target_types_distinct :
    ¬ Conv (.arr Rigid.unitTy wide) (.arr Rigid.unitTy Rigid.unitTy) := by
  have unit : ConversionNormal.BetaNormal Rigid.unitTy := .all (.arr .var .var)
  intro eq
  obtain ⟨t, l, r⟩ := ConversionCore.convJoin eq
  have left := ConversionNormal.normalStarEq (.arr unit (.all (k := .star) unit)) l
  have right := ConversionNormal.normalStarEq (.arr unit unit) r
  cases left.symm.trans right

/-- Reading only the source result sees I; it returns the one-column type. -/
theorem conclusion_recovers_one :
    (ProducersReadback.recover [] ((result (w := []) twoInputs 0).kinding.1)).map
      (fun a => a.val.realize .target) = some Rigid.unitTy := by
  have leaf : ConversionNormal.BetaNormal (.app (.var 0) Conversion.identity) :=
    .app .var (.abs .var) (by intro k t eq; cases eq)
  have normal : ConversionNormal.BetaNormal ((result (w := []) twoInputs 0).realize .source) :=
    .all (.arr leaf leaf)
  have read := ProducersReadback.recover_from_normal [] ((result (w := []) twoInputs 0).kinding.1) normal .refl
  have target := congrArg (Option.map (Code.realize .target)) read
  calc
    _ = (ProducersReadback.readNormal [] ((result (w := []) twoInputs 0).realize .source)).map
          (Code.realize .target) := by simpa only [Option.map_map, Function.comp_def] using target
    _ = some Rigid.unitTy := rfl

end FrontierResearch.Lowering.HiddenObservation
