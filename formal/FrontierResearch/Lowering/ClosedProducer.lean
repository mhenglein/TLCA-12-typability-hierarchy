import FrontierResearch.Lowering.DecoratedTyping
import FrontierResearch.Lowering.ObserverVariable

/-! Reading the two translated inputs at a type-level pair separates the
identity from arrow formation. The subject term is never inspected. -/
namespace FrontierResearch.Lowering.ClosedProducer

open Problem5 Problem5.Omega Decorated ObserverVariable

/-- Each represented kind has order two more than the original. -/
theorem lift_order (k : Kind) :
    F1.Boundary.kindOrder (liftKind k) = F1.Boundary.kindOrder k + 2 := by
  induction k with
  | star => rfl
  | arr u v hu hv =>
    simp only [liftKind, F1.Boundary.kindOrder, hu, hv]
    omega

/-- The final observer instantiation in this proof has order four. -/
theorem reader_order : F1.Boundary.kindOrder (liftKind Finite.highKind) = 4 := rfl

private abbrev target := [Kind.star, Kind.star]

/-- Under the observer binder the ordinary type variables are B and A.
The observed result first projects each represented proper type. -/
private def observedBody : Ty :=
  let i := tr (.var 1) I
  let d := tr (.var 1) D
  let a := value (.app (.var 0) i)
  let b := value (.app (.var 0) d)
  .arr a (.arr b a)

/-- Feed g a represented type carrying A in its tag. Return the tag of
the answer as the type that the term sees. -/
private def reader : Ty :=
  .abs (liftKind Finite.unaryKind)
    (pair (tag (.app (.var 0) (pair (.var 2) (.var 2)))) (.var 1))

private theorem common {a b : Ty} (n : Nat)
    (eq : ConversionKeys.passes n a = ConversionKeys.passes n b) : Conv a b := by
  have l := ConversionKeys.passes_conv n a
  rw [eq] at l
  exact l.trans (ConversionKeys.passes_conv n b).sym

private theorem observed_conversion :
    Conv (value (tr (.var 0) S)) (.all (liftKind Finite.highKind) observedBody) :=
  common 5 rfl

private theorem reader_conversion :
    Conv (instantiate observedBody reader) (.arr (.var 1) (.arr (.var 0) (.var 1))) :=
  common 10 rfl

private theorem observed_kind :
    HasKind target (.all (liftKind Finite.highKind) observedBody) .star := by
  repeat' first | exact HasKind.var rfl | apply HasKind.arr | apply HasKind.all |
    apply HasKind.abs | apply HasKind.app

private theorem reader_kind : HasKind target reader (liftKind Finite.highKind) := by
  repeat' first | exact HasKind.var rfl | apply HasKind.arr | apply HasKind.all |
    apply HasKind.abs | apply HasKind.app

/-- Open the translated scheme at the reader, then generalize its two independent outputs. -/
theorem read_two (h : HasType target [] m (value (tr (.var 0) S))) :
    HasType [] [] m W := by
  have generic := HasType.conv h observed_conversion observed_kind
  have chosen := HasType.inst generic reader_kind
  have kx : HasKind target (.var 1) .star := .var rfl
  have ky : HasKind target (.var 0) .star := .var rfl
  exact .gen (.gen (.conv chosen reader_conversion (.arr kx (.arr ky kx))))


/-- A closed proof can type the very same raw term at two independently
quantified proper types. The derivation may contain arbitrary redexes. -/
theorem closed_to_independent (h : HasType [] [] m S) : HasType [] [] m W := by
  apply read_two
  exact DecoratedTyping.tr_typing (e := [Kind.star, Kind.star]) (marker := Ty.var 0) h (.var rfl)

/-- Closed producers have the same extension at the two schemes in Fω. -/
theorem closed_iff : HasType [] [] m S ↔ HasType [] [] m W :=
  ⟨closed_to_independent, ObserverVariable.restrict_to_source⟩

end FrontierResearch.Lowering.ClosedProducer
