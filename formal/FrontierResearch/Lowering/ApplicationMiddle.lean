import FrontierResearch.Lowering.ApplicationInterface

/-! A concrete application control for the independent-interface theorem.

The term `f x` uses the proper Omega type `T → T` in its middle.  `T` has a
visible high-kind forall, so no proper F₁ type is convertible to it. -/
namespace FrontierResearch.Lowering.ApplicationMiddle

open Problem5 Problem5.Omega ConversionCore ConversionNormal ConversionKeys
open FiniteClients OpenObservations QuantifiedDomain ApplicationInterface
  DomainHeads SimultaneousInputs

private abbrev U : Ty := Rigid.unitTy
private abbrev unary : Kind := Rigid.unary
private abbrev high : Kind := Rigid.high

private abbrev T : Ty := .all high (.arr U U)
private abbrev F : Ty := .abs .star (.all high (.arr (.var 1) (.var 1)))

private abbrev fType : Ty :=
  .all .star (.arr (.arr (.var 0) (.var 0)) U)
private abbrev xType : Ty :=
  .all unary (.arr (.app (.var 0) U) (.app (.var 0) U))

private abbrev fTerm : Term := .lam Term.identity
private abbrev xTerm : Term := Term.identity
private abbrev middle : Ty := .arr T T

private theorem uKindOmega : HasKind d U .star :=
  .all (.arr (.var rfl) (.var rfl))

private theorem tKindOmega : HasKind [] T .star := by
  exact .all (.arr (uKindOmega (d := [high])) (uKindOmega (d := [high])))

theorem middleKindOmega : HasKind [] middle .star :=
  .arr tKindOmega tKindOmega

private theorem fKindOmega : HasKind [] F unary :=
  .abs (.all (.arr (.var rfl) (.var rfl)))

private theorem fTypeKindOmega : HasKind [] fType .star :=
  .all (.arr (.arr (.var rfl) (.var rfl)) (uKindOmega (d := [.star])))

private theorem xArgKindOmega : HasKind [unary]
    (.app (.var 0) U) .star :=
  .app (.var rfl) (uKindOmega (d := [unary]))

private theorem xTypeKindOmega : HasKind [] xType .star :=
  .all (.arr xArgKindOmega xArgKindOmega)

private theorem fTypeKindF1 : F1.HasKind [] fType .star :=
  .all (.arr (.arr (.var rfl) (.var rfl)) (.all (.arr (.var rfl) (.var rfl))))

private theorem xArgKindF1 : F1.HasKind [unary]
    (.app (.var 0) U) .star :=
  .app (.var rfl) (F1.HasKind.all (.arr (.var rfl) (.var rfl)))

private theorem xTypeKindF1 : F1.HasKind [] xType .star :=
  .all (.arr xArgKindF1 xArgKindF1)

private theorem fApply : Conv (.app F U) T := by
  change Conv
    (.app (.abs .star (.all high (.arr (.var 1) (.var 1)))) U)
    (.all high (.arr U U))
  exact .beta

private theorem fSource : HasType [] [] fTerm fType := by
  have idU : HasType [.star] [.arr (.var 0) (.var 0)] Term.identity U := by
    exact .gen (.lam (.var rfl) (.var rfl (.var rfl)))
  have body : HasType [.star] [] fTerm
      (.arr (.arr (.var 0) (.var 0)) U) := by
    exact .lam (.arr (.var rfl) (.var rfl)) idU
  exact .gen body

private theorem xSource : HasType [] [] xTerm xType := by
  apply HasType.gen (k := unary)
  exact .lam xArgKindOmega (.var rfl xArgKindOmega)

private theorem fAtT : HasType [] [fType] (.var 0) (.arr middle U) := by
  have source := HasType.var (i := 0) (g := [fType]) rfl fTypeKindOmega
  have inst := HasType.inst source tKindOmega
  simpa [fType, middle, U, Rigid.unitTy, instantiate, Ty.subst, liftSub] using inst

private theorem xAtF : HasType [] [xType] (.var 0) middle := by
  have source := HasType.var (i := 0) (g := [xType]) rfl xTypeKindOmega
  have inst := HasType.inst source fKindOmega
  have resultKind := middleKindOmega
  apply HasType.conv inst
  · exact .arr fApply fApply
  · exact resultKind

private theorem omegaApplication :
    HasType [] [] (.app fTerm xTerm) U := by
  have fInst : HasType [] [] fTerm (.arr middle U) := by
    have h := HasType.inst fSource tKindOmega
    simpa [fType, middle, U, Rigid.unitTy, instantiate, Ty.subst, liftSub] using h
  have xInst : HasType [] [] xTerm middle := by
    have h := HasType.inst xSource fKindOmega
    have h' : HasType [] [] xTerm (.arr (.app F U) (.app F U)) := by
      simpa [xType, U, Rigid.unitTy, instantiate, Ty.subst, liftSub] using h
    exact HasType.conv h' (.arr fApply fApply) (.arr tKindOmega tKindOmega)
  exact .app fInst xInst

private theorem tNotFirst (h : F1.HasKind [] T .star) : False := by
  cases h with
  | all _ => exact F1.not_firstKind_order_two inferInstance

theorem no_f1_middle :
    ∀ q, F1.HasKind [] q .star → ¬ Conv middle q := by
  intro q hq cv
  have same := LocalKinding.key_of_normal (F1.Embedding.hasKind_embed hq)
    (show BetaNormal middle from
      .arr
        (.all (.arr (.all (.arr .var .var)) (.all (.arr .var .var))))
        (.all (.arr (.all (.arr .var .var)) (.all (.arr .var .var))))) cv.sym
  have out := (F1.conv_wellKinded (ConversionReflection.key_in_f1 hq)).2
  rw [same] at out
  cases out with
  | arr hdom _ => exact tNotFirst hdom

private abbrev bTemplate : Ty := .arr (.var 0) (.var 0)
private abbrev cTemplate : Ty :=
  .arr (.app (.var 0) U) (.app (.var 0) U)

private theorem bTemplateKind : F1.HasKind [.star] bTemplate .star :=
  .arr (.var rfl) (.var rfl)

private theorem cTemplateKind : F1.HasKind [unary] cTemplate .star :=
  .arr (.app (.var rfl) (F1.HasKind.all (.arr (.var rfl) (.var rfl))))
    (.app (.var rfl) (F1.HasKind.all (.arr (.var rfl) (.var rfl))))

private theorem tArgument : Arguments [] [.star] [T] :=
  .cons tKindOmega .nil

private theorem fArgument : Arguments [] [unary] [F] :=
  .cons fKindOmega .nil

private theorem leftMiddle :
    Conv (bTemplate.subst (prefixSub [T])) middle := by
  exact .refl

private theorem rightMiddle :
    Conv (cTemplate.subst (prefixSub [F])) middle := by
  change Conv (.arr (.app F U) (.app F U)) (.arr T T)
  exact .arr fApply fApply

private theorem projectedInterface :
    ∃ vs ws, FirstArguments [] [.star] vs ∧ FirstArguments [] [unary] ws ∧
      F1.Conv [] .star
        (bTemplate.subst (prefixSub vs))
        (cTemplate.subst (prefixSub ws)) := by
  exact project_pair_via tArgument fArgument
    (⟨inferInstance, trivial⟩) (⟨inferInstance, trivial⟩) trivial
    bTemplate cTemplate middle bTemplateKind cTemplateKind
    leftMiddle rightMiddle

private theorem fSourceF1 : F1.HasType [] [] fTerm fType := by
  have idU : F1.HasType [.star] [.arr (.var 0) (.var 0)] Term.identity U := by
    exact .gen (.lam (.var rfl) (.var rfl (.var rfl)))
  have body : F1.HasType [.star] [] fTerm
      (.arr (.arr (.var 0) (.var 0)) U) := by
    exact .lam (.arr (.var rfl) (.var rfl)) idU
  exact .gen body

private theorem xSourceF1 : F1.HasType [] [] xTerm xType := by
  apply F1.HasType.gen (k := unary)
  exact .lam xArgKindF1 (.var rfl xArgKindF1)

/-! The same closed application is positive after the two independent
projections. -/
theorem positive_application :
    HasType [] [] fTerm fType ∧
    HasType [] [] xTerm xType ∧
    HasType [] [fType] (.var 0) (.arr middle U) ∧
    HasType [] [xType] (.var 0) middle ∧
    HasType [] [] (.app fTerm xTerm) U ∧
    ∃ vs ws, FirstArguments [] [.star] vs ∧ FirstArguments [] [unary] ws ∧
      F1.Conv [] .star
        (bTemplate.subst (prefixSub vs))
        (cTemplate.subst (prefixSub ws)) ∧
      F1.HasType [] [] fTerm
        (.arr (.arr (prefixSub vs 0) (prefixSub vs 0)) U) ∧
      F1.HasType [] [] xTerm
        (.arr (.app (prefixSub ws 0) U) (.app (prefixSub ws 0) U)) ∧
      F1.HasType [] [] (.app fTerm xTerm) U := by
  obtain ⟨vs, ws, kv, kw, cv⟩ := projectedInterface
  obtain ⟨v0, rfl, hv⟩ :
      ∃ v0, vs = [v0] ∧ F1.HasKind [] v0 .star := by
    cases kv with
    | cons h rest =>
      cases rest with
      | nil => exact ⟨_, rfl, h⟩
  obtain ⟨w0, rfl, hw⟩ :
      ∃ w0, ws = [w0] ∧ F1.HasKind [] w0 unary := by
    cases kw with
    | cons h rest =>
      cases rest with
      | nil => exact ⟨_, rfl, h⟩
  let v := v0
  let w := w0
  have fAtV : F1.HasType [] [] fTerm (.arr (.arr v v) U) := by
    have h := F1.HasType.inst fSourceF1 hv
    simpa [fType, v, U, Rigid.unitTy, instantiate, Ty.subst, liftSub, prefixSub] using h
  have xAtW : F1.HasType [] [] xTerm (.arr (.app w U) (.app w U)) := by
    have h := F1.HasType.inst xSourceF1 hw
    simpa [xType, w, U, Rigid.unitTy, instantiate, Ty.subst, liftSub, prefixSub] using h
  have cv' : F1.Conv [] .star (.arr v v)
      (.arr (.app w U) (.app w U)) := by
    simpa [bTemplate, cTemplate, v, w, U, Rigid.unitTy, prefixSub, Ty.subst,
      liftSub] using cv
  have fAtW : F1.HasType [] [] fTerm
      (.arr (.arr (.app w U) (.app w U)) U) := by
    have uKindF1 : F1.HasKind [] U .star :=
      .all (.arr (.var rfl) (.var rfl))
    have wUKind : F1.HasKind [] (.app w U) .star := .app hw uKindF1
    apply F1.HasType.conv fAtV
    · exact .arr cv' (.refl uKindF1)
    · exact .arr (.arr wUKind wUKind) uKindF1
  have appF1 : F1.HasType [] [] (.app fTerm xTerm) U :=
    .app fAtW xAtW
  exact ⟨fSource, xSource, fAtT, xAtF, omegaApplication,
    [v], [w], .cons hv .nil, .cons hw .nil, cv, fAtV, xAtW, appF1⟩

end FrontierResearch.Lowering.ApplicationMiddle
