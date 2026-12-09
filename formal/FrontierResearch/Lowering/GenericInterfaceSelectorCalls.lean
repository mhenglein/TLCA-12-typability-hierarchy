import FrontierResearch.Lowering.GenericCarrier
import FrontierResearch.Lowering.LocalConflict
import FrontierResearch.Lowering.Shared

/-! A selector-call control for Q034.  The shared source function is
`λp.λk.k p p`; its two occurrences of `p` are instantiated at two different
higher-order constructors.  The outer client then uses that same function at
two different ordinary parameters. -/

namespace FrontierResearch
namespace Lowering
namespace GenericInterfaceSelectorCalls

open Problem5 Problem5.Omega
open ConversionCore ConversionNormal ConversionKeys
open FiniteClients TransportShape TransportFamily TransportFamilyUses
open LocalKinding LocalProjection
open Finite (SlotExpr)

private abbrev U : Ty := Rigid.unitTy
private abbrev XtoX : Ty := Ty.arr U U
private abbrev high : Kind := Finite.highKind
private abbrev unary : Kind := Finite.unaryKind

private def E (a b : Ty) : Ty := .arr a (.arr b a)

/- `constX` is λY.X in the context `[X]`; the extra shift puts X below
the H and Y binders in `sBody`. -/
private def constX : Ty := .abs .star (.var 2)
private def constU : Ty := .abs .star U
private def constX1 : Ty := .abs .star (.var 1)

private def sBody : Ty :=
  .all high (E (.app (.var 0) constX) (.app (.var 0) constU))

private def fSource : Ty :=
  .all .star
    (.arr sBody
      (.arr (.arr (E U U) (.arr (E (.var 0) U) U)) U))

private def hZero : Ty := .abs unary U
private def hApply : Ty := .abs unary (.app (.var 0) U)

private def sourceFunction : Term :=
  .lam (.lam (.app (.app (.var 0) (.var 1)) (.var 1)))

private theorem uKind : HasKind d U .star :=
  .all (.arr (.var rfl) (.var rfl))

private theorem xKind : HasKind [.star] (.var 0) .star := .var rfl

private theorem hZeroKind : HasKind [.star] hZero high :=
  .abs (uKind (d := [unary, .star]))

private theorem hApplyKind : HasKind [.star] hApply high := by
  exact HasKind.abs (.app (.var rfl) (uKind (d := [unary, .star])))

private theorem constXKind : HasKind [high, .star] constX unary :=
  .abs (.var rfl)

private theorem constUKind : HasKind [high, .star] constU unary :=
  .abs (uKind (d := [.star, high, .star]))

private theorem sBodyKind : HasKind [.star] sBody .star := by
  exact HasKind.all (.arr
    (.app (.var rfl) constXKind)
    (.arr (.app (.var rfl) constUKind)
      (.app (.var rfl) constXKind)))

private theorem fSourceKind : HasKind [] fSource .star := by
  exact HasKind.all (.arr sBodyKind
    (.arr
      (.arr
        (.arr (uKind (d := [.star]))
          (.arr (uKind (d := [.star])) (uKind (d := [.star]))))
        (.arr (.arr xKind (.arr (uKind (d := [.star])) xKind))
          (uKind (d := [.star]))))
      (uKind (d := [.star]))))

private theorem sourceFunctionTyping :
    HasType [] [] sourceFunction fSource := by
  have pKind : HasKind [.star] sBody .star := sBodyKind
  let kType : Ty := .arr (E U U) (.arr (E (.var 0) U) U)
  have kKind : HasKind [.star] kType .star := by
    exact .arr
      (.arr (uKind (d := [.star])) (.arr (uKind (d := [.star])) (uKind (d := [.star]))))
      (.arr (.arr xKind (.arr (uKind (d := [.star])) xKind))
        (uKind (d := [.star])))
  have pVar : HasType [.star] [kType, sBody] (.var 1) sBody := .var rfl pKind
  have pZero := HasType.inst pVar hZeroKind
  have pApply := HasType.inst pVar hApplyKind
  have zeroX : Conv (.app hZero constX1) U := by
    have closed : instantiate U constX1 = U :=
      Shared.closed_omega_sub (uKind (d := [])) _
    exact (Conv.beta (k := unary)).trans (closed ▸ Conv.refl)
  have zeroU : Conv (.app hZero constU) U := by
    have closed : instantiate U constU = U :=
      Shared.closed_omega_sub (uKind (d := [])) _
    exact (Conv.beta (k := unary)).trans (closed ▸ Conv.refl)
  have applyX : Conv (.app hApply constX1) (.var 0) := by
    have first : Conv (.app constX1 U) (.var 0) := by
      simpa [constX1, instantiate, Ty.subst] using
        (Conv.beta (k := .star) (b := (.var 1)) (a := U))
    have step : instantiate (.app (.var 0) U) constX1 =
        .app constX1 U := by rfl
    exact (Conv.beta (k := unary)).trans (step ▸ first)
  have applyU : Conv (.app hApply constU) U := by
    have first : Conv (.app constU U) U := by
      have closed : instantiate U U = U :=
        Shared.closed_omega_sub (uKind (d := [])) _
      exact (Conv.beta (k := .star)).trans (closed ▸ Conv.refl)
    have step : instantiate (.app (.var 0) U) constU =
        .app constU U := by rfl
    exact (Conv.beta (k := unary)).trans (step ▸ first)
  have zeroConv : Conv
      (instantiate (E (.app (.var 0) constX) (.app (.var 0) constU)) hZero)
      (E U U) := by
    change Conv (E (.app hZero constX1) (.app hZero constU)) (E U U)
    exact .arr zeroX (.arr zeroU zeroX)
  have applyConv : Conv
      (instantiate (E (.app (.var 0) constX) (.app (.var 0) constU)) hApply)
      (E (.var 0) U) := by
    change Conv (E (.app hApply constX1) (.app hApply constU)) (E (.var 0) U)
    exact .arr applyX (.arr applyU applyX)
  have pZero' : HasType [.star] [kType, sBody] (.var 1) (E U U) :=
    .conv pZero zeroConv (by
      exact .arr (uKind (d := [.star]))
        (.arr (uKind (d := [.star])) (uKind (d := [.star]))))
  have pApply' : HasType [.star] [kType, sBody] (.var 1) (E (.var 0) U) :=
    .conv pApply applyConv (by
      exact .arr xKind (.arr (uKind (d := [.star])) xKind))
  have kVar : HasType [.star] [kType, sBody] (.var 0) kType := .var rfl kKind
  have body : HasType [.star] [kType, sBody] (.app (.app (.var 0) (.var 1)) (.var 1)) U :=
    .app (.app kVar pZero') pApply'
  have inner : HasType [.star] [sBody] (.lam (.app (.app (.var 0) (.var 1)) (.var 1)))
      (.arr kType U) := .lam kKind body
  have outer : HasType [.star] [] sourceFunction (.arr sBody (.arr kType U)) :=
    .lam pKind inner
  have outer' : HasType [.star] (List.map (Ty.rename Nat.succ) []) sourceFunction
      (.arr sBody (.arr kType U)) := by simpa using outer
  simpa [fSource, kType] using (Omega.HasType.gen outer')

private abbrev binary : Kind := .arr .star (.arr .star .star)

private def left : Ty := .abs .star (.abs .star (.var 1))
private def right : Ty := .abs .star (.abs .star (.var 0))

/-! These definitions are read in the context `[X,D,C]`, where C and D are
binary first-order constructors. -/
private def cAB : Ty := .app (.app (.var 4) (.var 1)) (.var 0)
private def dAB : Ty := .app (.app (.var 3) (.var 1)) (.var 0)
private def targetCarrier : Ty := .all .star (.all .star (E cAB dAB))
private def cUU : Ty := .app (.app (.var 2) U) U
private def dUU : Ty := .app (.app (.var 1) U) U
private def cXU : Ty := .app (.app (.var 2) (.var 0)) U
private def dXU : Ty := .app (.app (.var 1) (.var 0)) U
private def targetFirst : Ty := E cUU dUU
private def targetSecond : Ty := E cXU dXU
private def targetContinuation : Ty :=
  .arr targetFirst (.arr targetSecond U)
private def fTarget : Ty :=
  .all binary (.all binary (.all .star
    (.arr targetCarrier (.arr targetContinuation U))))

private theorem leftKind : F1.HasKind [] left binary := by
  exact .abs (.abs (.var rfl))

private theorem rightKind : F1.HasKind [] right binary := by
  exact .abs (.abs (.var rfl))

private theorem targetUKind : F1.HasKind [ .star, binary, binary ] U .star :=
  .all (.arr (.var rfl) (.var rfl))

private theorem targetXKind :
    F1.HasKind [.star, binary, binary] (.var 0) .star := .var rfl

private theorem cABKind :
    F1.HasKind [.star, .star, .star, binary, binary] cAB .star := by
  exact .app (.app (.var (by simp)) (.var rfl)) (.var rfl)

private theorem dABKind :
    F1.HasKind [.star, .star, .star, binary, binary] dAB .star := by
  exact .app (.app (.var (by simp)) (.var rfl)) (.var rfl)

private theorem targetCarrierKind :
    F1.HasKind [.star, binary, binary] targetCarrier .star := by
  exact .all (.all (.arr cABKind (.arr dABKind cABKind)))

private theorem cUUKind : F1.HasKind [.star, binary, binary] cUU .star := by
  exact .app (.app (.var rfl) targetUKind) targetUKind

private theorem dUUKind : F1.HasKind [.star, binary, binary] dUU .star := by
  exact .app (.app (.var rfl) targetUKind) targetUKind

private theorem cXUKind : F1.HasKind [.star, binary, binary] cXU .star := by
  exact .app (.app (.var rfl) targetXKind) targetUKind

private theorem dXUKind : F1.HasKind [.star, binary, binary] dXU .star := by
  exact .app (.app (.var rfl) targetXKind) targetUKind

private theorem targetFirstKind :
    F1.HasKind [.star, binary, binary] targetFirst .star :=
  .arr cUUKind (.arr dUUKind cUUKind)

private theorem targetSecondKind :
    F1.HasKind [.star, binary, binary] targetSecond .star :=
  .arr cXUKind (.arr dXUKind cXUKind)

private theorem targetContinuationKind :
    F1.HasKind [.star, binary, binary] targetContinuation .star :=
  .arr targetFirstKind (.arr targetSecondKind targetUKind)

private abbrev targetFunction := sourceFunction

private theorem targetFunctionTyping :
    F1.HasType [] [] targetFunction fTarget := by
  have pVar : F1.HasType [.star, binary, binary]
      [targetContinuation, targetCarrier] (.var 1) targetCarrier :=
    .var rfl targetCarrierKind
  have pU1 := F1.HasType.inst pVar targetUKind
  have pU2 := F1.HasType.inst pU1 targetUKind
  change F1.HasType [.star, binary, binary]
      [targetContinuation, targetCarrier] (.var 1) targetFirst at pU2
  have pX1 := F1.HasType.inst pVar targetXKind
  have pX2 := F1.HasType.inst pX1 targetUKind
  change F1.HasType [.star, binary, binary]
      [targetContinuation, targetCarrier] (.var 1) targetSecond at pX2
  have kVar : F1.HasType [.star, binary, binary]
      [targetContinuation, targetCarrier] (.var 0) targetContinuation :=
    .var rfl targetContinuationKind
  have body : F1.HasType [.star, binary, binary]
      [targetContinuation, targetCarrier]
      (.app (.app (.var 0) (.var 1)) (.var 1)) U :=
    .app (.app kVar pU2) pX2
  have inner : F1.HasType [.star, binary, binary] [targetCarrier]
      (.lam (.app (.app (.var 0) (.var 1)) (.var 1)))
      (.arr targetContinuation U) := .lam targetContinuationKind body
  have outer : F1.HasType [.star, binary, binary] []
      (.lam (.lam (.app (.app (.var 0) (.var 1)) (.var 1))))
      (.arr targetCarrier (.arr targetContinuation U)) :=
    .lam targetCarrierKind inner
  have outer' : F1.HasType [.star, binary, binary]
      (List.map (Ty.rename Nat.succ) [])
      targetFunction (.arr targetCarrier (.arr targetContinuation U)) := by
    simpa [sourceFunction] using outer
  have g1 := F1.HasType.gen outer'
  have g2 : F1.HasType [binary, binary] [] targetFunction
      (.all .star (.arr targetCarrier (.arr targetContinuation U))) := by
    simpa using g1
  have g2' : F1.HasType [binary, binary]
      (List.map (Ty.rename Nat.succ) []) targetFunction
      (.all .star (.arr targetCarrier (.arr targetContinuation U))) := by
    simpa using g2
  have g3 := F1.HasType.gen g2'
  have g3' : F1.HasType [binary] [] targetFunction
      (.all binary (.all .star (.arr targetCarrier (.arr targetContinuation U)))) := by
    simpa using g3
  have g3'' : F1.HasType [binary]
      (List.map (Ty.rename Nat.succ) []) targetFunction
      (.all binary (.all .star (.arr targetCarrier (.arr targetContinuation U)))) := by
    simpa using g3'
  have g4 := F1.HasType.gen g3''
  simpa [fTarget] using g4

private def secondProjection : Term := .lam (.lam (.var 0))
private def firstProjection : Term := Term.kestrel

private def rawLeftAB : Ty := .app (.app left (.var 1)) (.var 0)
private def rawRightAB : Ty := .app (.app right (.var 1)) (.var 0)
private def rawCarrier0 : Ty := .all .star (.all .star (E rawLeftAB rawLeftAB))
private def rawCarrier1 : Ty := .all .star (.all .star (E rawLeftAB rawRightAB))
private def rawLeftUU : Ty := .app (.app left U) U
private def rawRightUU : Ty := .app (.app right U) U
private def rawLeftXU : Ty := .app (.app left XtoX) U
private def rawRightXU : Ty := .app (.app right XtoX) U
private def rawFirst0 : Ty := E rawLeftUU rawLeftUU
private def rawSecond0 : Ty := E rawLeftUU rawLeftUU
private def rawFirst1 : Ty := E rawLeftUU rawRightUU
private def rawSecond1 : Ty := E rawLeftXU rawRightXU
private def rawContinuation0 : Ty := .arr rawFirst0 (.arr rawSecond0 U)
private def rawContinuation1 : Ty := .arr rawFirst1 (.arr rawSecond1 U)

private theorem uKindF : F1.HasKind d U .star :=
  .all (.arr (.var rfl) (.var rfl))

private theorem rawLeftABKind :
    F1.HasKind [.star, .star] rawLeftAB .star := by
  have hLeft : F1.HasKind [.star, .star] left binary :=
    Shared.closed_kind leftKind
  exact .app (.app hLeft (by exact .var rfl)) (by exact .var rfl)

private theorem rawRightABKind :
    F1.HasKind [.star, .star] rawRightAB .star := by
  have hRight : F1.HasKind [.star, .star] right binary :=
    Shared.closed_kind rightKind
  exact .app (.app hRight (by exact .var rfl)) (by exact .var rfl)

private theorem rawLeftUUKind : F1.HasKind [] rawLeftUU .star := by
  have hLeft : F1.HasKind [] left binary := leftKind
  exact .app (.app hLeft (uKindF (d := []))) (uKindF (d := []))

private theorem rawRightUUKind : F1.HasKind [] rawRightUU .star := by
  have hRight : F1.HasKind [] right binary := rightKind
  exact .app (.app hRight (uKindF (d := []))) (uKindF (d := []))

private theorem xToXKindF : F1.HasKind d XtoX .star :=
  .arr (uKindF (d := d)) (uKindF (d := d))

private theorem rawLeftXUKind : F1.HasKind [] rawLeftXU .star := by
  have hLeft : F1.HasKind [] left binary := leftKind
  exact .app (.app hLeft (xToXKindF (d := []))) (uKindF (d := []))

private theorem rawRightXUKind : F1.HasKind [] rawRightXU .star := by
  have hRight : F1.HasKind [] right binary := rightKind
  exact .app (.app hRight (xToXKindF (d := []))) (uKindF (d := []))

private theorem rawFirst0Kind : F1.HasKind [] rawFirst0 .star :=
  .arr rawLeftUUKind (.arr rawLeftUUKind rawLeftUUKind)

private theorem rawSecond0Kind : F1.HasKind [] rawSecond0 .star := rawFirst0Kind

private theorem rawFirst1Kind : F1.HasKind [] rawFirst1 .star :=
  .arr rawLeftUUKind (.arr rawRightUUKind rawLeftUUKind)

private theorem rawSecond1Kind : F1.HasKind [] rawSecond1 .star :=
  .arr rawLeftXUKind (.arr rawRightXUKind rawLeftXUKind)

private theorem rawLeftUUConv :
    F1.Conv [] .star rawLeftUU U := by
  have h₁ : F1.Conv [] unary (.app left U) (.abs .star U) := by
    simpa [left, instantiate, Ty.subst, liftSub, Ty.rename, upRen,
      Rigid.unitTy] using
      (F1.Conv.beta (d := []) (j := unary)
        (b := .abs .star (.var 1)) (a := U)
        (.abs (.var rfl)) (uKindF (d := []))
        (.abs (uKindF (d := [.star]))))
  have h₂ : F1.Conv [] .star (.app (.abs .star U) U) U := by
    have hb := F1.Conv.beta (d := []) (j := .star)
      (b := U) (a := U) (uKindF (d := [.star]))
      (uKindF (d := [])) (uKindF (d := []))
    have hc : instantiate U U = U :=
      Shared.closed_sub (uKindF (d := [])) _
    exact hc ▸ hb
  have h₁' : F1.Conv [] .star
      (.app (.app left U) U) (.app (.abs .star U) U) :=
    F1.Conv.app h₁ (F1.Conv.refl (uKindF (d := [])))
  exact h₁'.trans h₂

private theorem rawRightUUConv :
    F1.Conv [] .star rawRightUU U := by
  have h₁ : F1.Conv [] unary (.app right U) (.abs .star (.var 0)) := by
    simpa [right, instantiate, Ty.subst, liftSub, Ty.rename, upRen,
      Rigid.unitTy] using
      (F1.Conv.beta (d := []) (j := unary)
        (b := .abs .star (.var 0)) (a := U)
        (.abs (.var rfl)) (uKindF (d := []))
        (.abs (.var rfl)))
  have h₂ : F1.Conv [] .star
      (.app (.abs .star (.var 0)) U) U := by
    simpa [instantiate, Ty.subst] using
      (F1.Conv.beta (d := []) (j := .star)
        (b := .var 0) (a := U) (.var rfl)
        (uKindF (d := [])) (uKindF (d := [])))
  have h₁' : F1.Conv [] .star
      (.app (.app right U) U)
      (.app (.abs .star (.var 0)) U) :=
    F1.Conv.app h₁ (F1.Conv.refl (uKindF (d := [])))
  exact h₁'.trans h₂

private theorem rawP0TypingAt (g : List Ty) :
    F1.HasType [] g secondProjection rawCarrier0 := by
  have h : F1.HasKind [ .star, .star ] rawLeftAB .star := rawLeftABKind
  have hgen : F1.HasType [] g (.lam (.lam (.var 0))) rawCarrier0 :=
    .gen (.gen (.lam h (.lam h (.var rfl h))))
  simpa [secondProjection] using hgen

private theorem rawP1TypingAt (g : List Ty) :
    F1.HasType [] g firstProjection rawCarrier1 := by
  have h1 : F1.HasKind [.star, .star] rawLeftAB .star := rawLeftABKind
  have h2 : F1.HasKind [.star, .star] rawRightAB .star := rawRightABKind
  have hgen : F1.HasType [] g (.lam (.lam (.var 1))) rawCarrier1 :=
    .gen (.gen (.lam h1 (.lam h2 (.var rfl h1))))
  simpa [firstProjection, Term.kestrel] using hgen

private def pZeroSource : Ty :=
  .all high (E (.app (.var 0) constU) (.app (.var 0) constU))
private def constT : Ty := .abs .star XtoX
private def pApplySource : Ty :=
  .all high (E (.app (.var 0) constT) (.app (.var 0) constU))

private def continuationTerm : Term :=
  .lam (.lam (.app (.app (.var 1) Term.identity) Term.identity))

private def client : Term :=
  .lam (.lam
    (.app (.app (.var 0)
      (.app (.app (.var 1) secondProjection) continuationTerm))
      (.app (.app (.var 1) firstProjection) continuationTerm)))

/-- The closed subject used below.  Its two occurrences of `.var 1` are the
same term-variable declaration for `f`; only its two arguments are changed. -/
def sharedSelectorClient : Term := client

private theorem xToXKind : HasKind d XtoX .star :=
  .arr (uKind (d := d)) (uKind (d := d))

private theorem pZeroSourceTypingAt (g : List Ty) :
    HasType [] g secondProjection pZeroSource := by
  have hk : HasKind [high] (.app (.var 0) constU) .star :=
    .app (.var rfl) (.abs (uKind (d := [.star, high])))
  exact .gen (.lam hk (.lam hk (.var rfl hk)))

private theorem pApplySourceTypingAt (g : List Ty) :
    HasType [] g firstProjection pApplySource := by
  have hkT : HasKind [high] XtoX .star := xToXKind
  have hcT : HasKind [high] constT unary :=
    .abs (xToXKind (d := [.star, high]))
  have hcU : HasKind [high] constU unary :=
    .abs (uKind (d := [.star, high]))
  have hT : HasKind [high] (.app (.var 0) constT) .star :=
    .app (.var rfl) hcT
  have hU : HasKind [high] (.app (.var 0) constU) .star :=
    .app (.var rfl) hcU
  exact .gen (.lam hT (.lam hU (.var rfl hT)))

private theorem identitySourceTypingAt (g : List Ty) :
    HasType [] g Term.identity U :=
  .gen (.lam (.var rfl) (.var rfl (.var rfl)))

private theorem continuationZeroSourceTypingAt (g : List Ty) :
    HasType [] g continuationTerm
      (.arr (E U U) (.arr (E U U) U)) := by
  have aKind : HasKind [] (E U U) .star :=
    .arr (uKind (d := []))
      (.arr (uKind (d := [])) (uKind (d := [])))
  have id1 : HasType [] (E U U :: E U U :: g) (.var 1) (E U U) := .var rfl aKind
  have id2 : HasType [] (E U U :: E U U :: g) Term.identity U := identitySourceTypingAt _
  have app1 : HasType [] (E U U :: E U U :: g)
      (.app (.var 1) Term.identity) (.arr U U) := .app id1 id2
  have app2 : HasType [] (E U U :: E U U :: g)
      (.app (.app (.var 1) Term.identity) Term.identity) U := .app app1 id2
  exact .lam aKind (.lam aKind app2)

private theorem continuationApplySourceTypingAt (g : List Ty) :
    HasType [] g continuationTerm
      (.arr (E U U) (.arr (E XtoX U) U)) := by
  have aKind : HasKind [] (E U U) .star :=
    .arr (uKind (d := []))
      (.arr (uKind (d := [])) (uKind (d := [])))
  have id1 : HasType [] (E XtoX U :: E U U :: g) (.var 1) (E U U) := .var rfl aKind
  have id2 : HasType [] (E XtoX U :: E U U :: g) Term.identity U := identitySourceTypingAt _
  have app1 : HasType [] (E XtoX U :: E U U :: g)
      (.app (.var 1) Term.identity) (.arr U U) := .app id1 id2
  have app2 : HasType [] (E XtoX U :: E U U :: g)
      (.app (.app (.var 1) Term.identity) Term.identity) U := .app app1 id2
  have bKind : HasKind [] (E XtoX U) .star :=
    .arr (xToXKind (d := [])) (.arr (uKind (d := [])) (xToXKind (d := [])))
  exact .lam aKind (.lam bKind app2)

private abbrev outerKType : Ty := .arr U (.arr U U)

private theorem sourceClientTyping :
    HasType [] [] client (.arr fSource (.arr outerKType U)) := by
  have fVar : HasType [] [outerKType, fSource] (.var 1) fSource :=
    .var rfl fSourceKind
  have hVar : HasType [] [outerKType, fSource] (.var 0) outerKType :=
    .var rfl (by
      exact .arr (uKind (d := [])) (.arr (uKind (d := [])) (uKind (d := []))))
  have f0 := HasType.inst fVar (uKind (d := []))
  change HasType [] [outerKType, fSource] (.var 1)
    (.arr pZeroSource
      (.arr (.arr (E U U) (.arr (E U U) U)) U)) at f0
  have f1 := HasType.inst fVar (xToXKind (d := []))
  change HasType [] [outerKType, fSource] (.var 1)
    (.arr pApplySource
      (.arr (.arr (E U U) (.arr (E XtoX U) U)) U)) at f1
  have c0 := HasType.app f0 (pZeroSourceTypingAt [outerKType, fSource])
  have c0' := HasType.app c0 (continuationZeroSourceTypingAt [outerKType, fSource])
  have c1 := HasType.app f1 (pApplySourceTypingAt [outerKType, fSource])
  have c1' := HasType.app c1 (continuationApplySourceTypingAt [outerKType, fSource])
  have hbody : HasType [] [outerKType, fSource]
      (.app (.app (.var 0)
        (.app (.app (.var 1) secondProjection) continuationTerm))
        (.app (.app (.var 1) firstProjection) continuationTerm)) U :=
    .app (.app hVar c0') c1'
  have hlam : HasType [] [fSource] (.lam
      (.app (.app (.var 0)
        (.app (.app (.var 1) secondProjection) continuationTerm))
        (.app (.app (.var 1) firstProjection) continuationTerm)))
      (.arr outerKType U) := .lam
        (.arr (uKind (d := [])) (.arr (uKind (d := [])) (uKind (d := [])))) hbody
  simpa [client] using (.lam fSourceKind hlam)

private theorem targetIdentityTypingAt (g : List Ty) :
    F1.HasType [] g Term.identity U :=
  .gen (.lam (.var rfl) (.var rfl (.var rfl)))

private theorem targetIdentityAt (g : List Ty) (t : Ty)
    (ht : F1.HasKind [] t .star) (hc : F1.Conv [] .star t U) :
    F1.HasType [] g Term.identity t := by
  exact .conv (targetIdentityTypingAt g) hc.sym ht

private theorem continuationTarget0TypingAt (g : List Ty) :
    F1.HasType [] g continuationTerm rawContinuation0 := by
  have id : F1.HasType [] (rawSecond0 :: rawFirst0 :: g)
      Term.identity rawLeftUU :=
    targetIdentityAt _ rawLeftUU rawLeftUUKind rawLeftUUConv
  have a : F1.HasType [] (rawSecond0 :: rawFirst0 :: g)
      (.var 1) (Ty.arr rawLeftUU (.arr rawLeftUU rawLeftUU)) := by
    exact .var rfl (by simpa [rawFirst0, E] using rawFirst0Kind)
  have app1 : F1.HasType [] (rawSecond0 :: rawFirst0 :: g)
      (.app (.var 1) Term.identity) (Ty.arr rawLeftUU rawLeftUU) := .app a id
  have app2 : F1.HasType [] (rawSecond0 :: rawFirst0 :: g)
      (.app (.app (.var 1) Term.identity) Term.identity) rawLeftUU :=
    .app app1 id
  have out : F1.HasType [] (rawSecond0 :: rawFirst0 :: g)
      (.app (.app (.var 1) Term.identity) Term.identity) U :=
    .conv app2 rawLeftUUConv (uKindF (d := []))
  exact .lam rawFirst0Kind (.lam rawSecond0Kind out)

private theorem continuationTarget1TypingAt (g : List Ty) :
    F1.HasType [] g continuationTerm rawContinuation1 := by
  have idLeft : F1.HasType [] (rawSecond1 :: rawFirst1 :: g)
      Term.identity rawLeftUU :=
    targetIdentityAt _ rawLeftUU rawLeftUUKind rawLeftUUConv
  have idRight : F1.HasType [] (rawSecond1 :: rawFirst1 :: g)
      Term.identity rawRightUU :=
    targetIdentityAt _ rawRightUU rawRightUUKind rawRightUUConv
  have a : F1.HasType [] (rawSecond1 :: rawFirst1 :: g)
      (.var 1) (Ty.arr rawLeftUU (.arr rawRightUU rawLeftUU)) := by
    exact .var rfl (by simpa [rawFirst1, E] using rawFirst1Kind)
  have app1 : F1.HasType [] (rawSecond1 :: rawFirst1 :: g)
      (.app (.var 1) Term.identity) (Ty.arr rawRightUU rawLeftUU) :=
    .app a idLeft
  have app2 : F1.HasType [] (rawSecond1 :: rawFirst1 :: g)
      (.app (.app (.var 1) Term.identity) Term.identity) rawLeftUU :=
    .app app1 idRight
  have out : F1.HasType [] (rawSecond1 :: rawFirst1 :: g)
      (.app (.app (.var 1) Term.identity) Term.identity) U :=
    .conv app2 rawLeftUUConv (uKindF (d := []))
  exact .lam rawFirst1Kind (.lam rawSecond1Kind out)

private theorem targetFunctionKind : F1.HasKind [] fTarget .star := by
  exact .all (.all (.all (.arr targetCarrierKind
    (.arr targetContinuationKind targetUKind))))

private theorem targetClientTyping :
    F1.HasType [] [] client (.arr fTarget (.arr outerKType U)) := by
  have fVar : F1.HasType [] [outerKType, fTarget] (.var 1) fTarget :=
    .var rfl targetFunctionKind
  have hVar : F1.HasType [] [outerKType, fTarget] (.var 0) outerKType :=
    .var rfl (by
      exact .arr (uKindF (d := []))
        (.arr (uKindF (d := [])) (uKindF (d := []))))
  have f0C := F1.HasType.inst fVar leftKind
  have f0D := F1.HasType.inst f0C leftKind
  have f0X := F1.HasType.inst f0D (uKindF (d := []))
  change F1.HasType [] [outerKType, fTarget] (.var 1)
    (.arr rawCarrier0 (.arr rawContinuation0 U)) at f0X
  have f1C := F1.HasType.inst fVar leftKind
  have f1D := F1.HasType.inst f1C rightKind
  have f1X := F1.HasType.inst f1D (xToXKindF (d := []))
  change F1.HasType [] [outerKType, fTarget] (.var 1)
    (.arr rawCarrier1 (.arr rawContinuation1 U)) at f1X
  have c0 := F1.HasType.app f0X (rawP0TypingAt [outerKType, fTarget])
  have c0' := F1.HasType.app c0
    (continuationTarget0TypingAt [outerKType, fTarget])
  have c1 := F1.HasType.app f1X (rawP1TypingAt [outerKType, fTarget])
  have c1' := F1.HasType.app c1
    (continuationTarget1TypingAt [outerKType, fTarget])
  have hbody : F1.HasType [] [outerKType, fTarget]
      (.app (.app (.var 0)
        (.app (.app (.var 1) secondProjection) continuationTerm))
        (.app (.app (.var 1) firstProjection) continuationTerm)) U :=
    .app (.app hVar c0') c1'
  have hlam : F1.HasType [] [fTarget]
      (.lam (.app (.app (.var 0)
        (.app (.app (.var 1) secondProjection) continuationTerm))
        (.app (.app (.var 1) firstProjection) continuationTerm)))
      (.arr outerKType U) :=
    .lam (.arr (uKindF (d := []))
      (.arr (uKindF (d := [])) (uKindF (d := [])))) hbody
  simpa [client] using (.lam targetFunctionKind hlam)

/-- A closed two-call witness for the selector interface.

The source call at `X = U` uses the second projection with `C = D = left`.
The second call uses the first projection at `X = U → U`, with
`C = left` and `D = right`.  Both calls use the same raw `f` declaration and
the same continuation subject.  The target proof keeps both constructor
parameters quantified and specializes them only at each call. -/
theorem two_call_closed :
    HasType [] [] sharedSelectorClient (.arr fSource (.arr outerKType U)) ∧
      F1.HasType [] [] sharedSelectorClient
        (.arr fTarget (.arr outerKType U)) := by
  constructor
  · simpa [sharedSelectorClient] using sourceClientTyping
  · simpa [sharedSelectorClient] using targetClientTyping

/-- Apply the shared client to its actual function and outer continuation. -/
def finished : Term :=
  .app (.app sharedSelectorClient sourceFunction) Term.kestrel

theorem finished_at_U :
    HasType [] [] finished Rigid.unitTy ∧ F1.HasType [] [] finished Rigid.unitTy := by
  have sourceK : HasType [] [] Term.kestrel outerKType :=
    .lam uKind (.lam uKind (.var rfl uKind))
  have targetK : F1.HasType [] [] Term.kestrel outerKType :=
    .lam uKindF (.lam uKindF (.var rfl uKindF))
  exact ⟨.app (.app two_call_closed.1 sourceFunctionTyping) sourceK,
    .app (.app two_call_closed.2 targetFunctionTyping) targetK⟩

end GenericInterfaceSelectorCalls
end Lowering
end FrontierResearch
