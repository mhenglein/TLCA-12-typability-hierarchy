import FrontierResearch.Lowering.QuantifiedBinaryFrame


namespace FrontierResearch.Lowering.BinaryReviewClient

open Problem5 Problem5.Omega
open BinaryProbes BinaryArrowWitness ArrowObservationAlgebra

def highDependent : Ty :=
  .abs .star (.abs .star (.all .star (.arr (.var 0) (.var 2))))

theorem highDependent_kind : HasKind [] highDependent BinaryProbes.binary := by
  exact .abs (.abs (.all (.arr (.var rfl) (.var rfl))))

def freshCode : Bool :=
  BinaryArrowWitness.accepts
    (ArrowObservationAlgebra.ofKind
      (BinaryArrowWitness.probe_kind highDependent_kind)).raw

theorem freshCode_false : freshCode = false := by
  let kg := BinaryArrowWitness.probe_kind highDependent_kind
  let normal := Ty.all .star (.arr (.var 0) (.var 2))
  have red : Conv (BinaryArrowWitness.probe highDependent) normal :=
    (Conv.app Conv.beta Conv.refl).trans Conv.beta
  have same : (ofKind kg).raw = normal :=
    ObserverPairs.same_normal (ofKind kg).normal (.all (.arr .var .var)) ((toNormal kg).sym.trans red)
  unfold freshCode
  rw [same]; decide

def highArgA : Ty := .all .star (.var 0)

theorem highArgA_kind : HasKind [] highArgA .star := by
  exact .all (.var rfl)

def highArgB : Ty := .all .star (.arr (.var 0) (.var 0))

theorem highArgB_kind : HasKind [] highArgB .star := by
  exact .all (.arr (.var rfl) (.var rfl))

def highStar : Ty := BinaryProbes.eval highDependent (highArgA, highArgB)

theorem highStar_kind : HasKind [] highStar .star := by
  exact .app (.app highDependent_kind highArgA_kind) highArgB_kind

def highValue : ArrowObservationAlgebra.Value [] :=
  ArrowObservationAlgebra.ofKind highStar_kind

def highValues : Fin 14 → Ty := fun _ => highStar

def highForm : ArrowObservationAlgebra.Form [] 2 :=
  .coeff highValue

theorem highForm_fits : BinaryRepresentations.Fits highValues highForm highForm := by
  unfold BinaryRepresentations.Fits highForm highValues
  simp only [ArrowObservationAlgebra.Form.run]
  exact ⟨.refl, .refl,
    (ArrowObservationAlgebra.toNormal highStar_kind).sym,
    (ArrowObservationAlgebra.toNormal highStar_kind).sym⟩

theorem highDependent_uniform :
    ∃ p, F1.HasType [] [] (F1.Q010.numeral 1) p ∧
      HasType [] [p] (.var 0)
        (OpenObservations.quantify [] (BinaryRepresentations.body highValues)) := by
  obtain ⟨p, supplier, lookup, _⟩ := BinaryRepresentations.uniform
    (v := highValues) (proper := fun _ => highStar_kind)
    (g := highForm) (y := highForm) highForm_fits
  exact ⟨p, supplier, lookup⟩


end FrontierResearch.Lowering.BinaryReviewClient


namespace FrontierResearch.Lowering.QuantifiedBinaryFrameReview

open Problem5 Problem5.Omega
open BinaryPresentation BinaryRepresentations OpenObservations

def idTy : Ty := .all .star (.arr (.var 0) (.var 0))

theorem idTy_kind : HasKind [] idTy .star := by
  exact .all (.arr (.var rfl) (.var rfl))

def constTy : Ty := .all .star (.arr (.var 0) (.arr (.var 0) (.var 0)))

theorem constTy_kind : HasKind [] constTy .star := by
  exact .all (.arr (.var rfl) (.arr (.var rfl) (.var rfl)))

theorem quantified_omega_kind : HasKind [] QuantifiedBinaryFrame.quantified Rigid.unary := by
  exact .abs (.all (.arr (.var rfl) (.var rfl)))

theorem framed_specialization :
    F1.HasType [] [] (F1.Q010.numeral 1)
        (BinaryPresentation.declaration QuantifiedBinaryFrame.row) ∧
      HasType [] [BinaryPresentation.declaration QuantifiedBinaryFrame.row] (.var 0)
        (quantify [] (QuantifiedBinaryFrame.original
          QuantifiedBinaryFrame.quantified idTy constTy idTy constTy)) := by
  obtain ⟨supplier, lookup, _⟩ := QuantifiedBinaryFrame.family
    (u := idTy) (t := constTy) (v := idTy) (w := constTy)
    (k := QuantifiedBinaryFrame.quantified)
    idTy_kind constTy_kind idTy_kind constTy_kind
    quantified_omega_kind
  exact ⟨supplier, lookup⟩

theorem framed_client_transport :
    ∀ {d z}, F1.FirstContext d → F1.HasKind d z .star →
      HasType d [quantify [] (QuantifiedBinaryFrame.original
        QuantifiedBinaryFrame.quantified idTy constTy idTy constTy)] (.var 0) z →
      F1.HasType d [BinaryPresentation.declaration QuantifiedBinaryFrame.row] (.var 0) z := by
  obtain ⟨_, _, clients⟩ := QuantifiedBinaryFrame.family
    (u := idTy) (t := constTy) (v := idTy) (w := constTy)
    (k := QuantifiedBinaryFrame.quantified)
    idTy_kind constTy_kind idTy_kind constTy_kind
    quantified_omega_kind
  exact clients


end FrontierResearch.Lowering.QuantifiedBinaryFrameReview
