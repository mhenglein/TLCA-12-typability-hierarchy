import FrontierResearch.Lowering.QuantifiedCallResult

namespace FlexiblePrefixReview
open FrontierResearch FrontierResearch.Problem5 FrontierResearch.Problem5.Omega
open FrontierResearch.Lowering CriticalDemands

private abbrev U := Rigid.unitTy
private abbrev W := Ty.all .star (.all .star (.arr (.var 1) (.arr (.var 0) (.var 1))))
private abbrev bot := FreeHeadLowering.bottom
private def dom (r : Ty) := Ty.all .star (.arr (.var 0) (r.rename Nat.succ))
private abbrev P := Ty.all .star (.arr (dom (.var 0)) (.var 0))
private abbrev Q := Ty.all .star (FixedCallDomain.scheme (dom (.var 0)))
private abbrev xx := Term.app (.var 0) (.var 0)
private abbrev guarded : Term := .lam (.app (.lam (.var 2)) xx)

private theorem ku : F1.HasKind d U .star := .all (.arr (.var rfl) (.var rfl))
private theorem kw : F1.HasKind d W .star := .all (.all (.arr (.var rfl) (.arr (.var rfl) (.var rfl))))
private theorem kb : F1.HasKind d bot .star := .all (.var rfl)

private theorem original : F1.HasType [] (context 1) guarded P := by
  have kd : F1.HasKind [.star] (dom (.var 0)) .star := .all (.arr (.var rfl) (.var rfl))
  have x : F1.HasType [.star] [dom (.var 0),bot] (.var 0) (dom (.var 0)) := .var rfl kd
  have hx : F1.HasType [.star] [dom (.var 0),bot] xx (.var 0) := .app (.inst x kd) x
  apply F1.HasType.gen
  apply F1.HasType.lam kd
  exact .app (.lam (.var rfl) (.inst (.var (a := bot) rfl kb) (F1.HasKind.var (i := 0) rfl))) hx

-- One declaration, two different closed inhabited domains. This also checks
-- the reversed choices of result on actual applications to λ_.I and λ_.K.
private theorem two_calls (hq : F1.HasType [] g u Q) :
    F1.HasType [] g (.app u (.lam Term.identity)) W ∧
    F1.HasType [] g (.app u (.lam Term.kestrel)) U := by
  have giveI : F1.HasType [] g (.lam Term.identity) (dom U) :=
    .gen (.lam (.var rfl) (.gen (.lam (.var rfl) (.var rfl (.var rfl)))))
  have giveK : F1.HasType [] g (.lam Term.kestrel) (dom W) :=
    .gen (.lam (.var rfl) (.gen (.gen
      (.lam (.var rfl) (.lam (.var rfl) (.var (i := 1) rfl (.var rfl)))))))
  exact ⟨.app (.inst (.inst hq ku) kw) giveI, .app (.inst (.inst hq kw) ku) giveK⟩

-- (λf.λk.k (f (λ_.I)) (f (λ_.K)) f) guarded
private def combined : Term :=
  .app (.lam (.lam (.app (.app (.app (.var 0)
     (.app (.var 1) (.lam Term.identity))) (.app (.var 1) (.lam Term.kestrel))) (.var 1)))) guarded

/-- Within one unreduced program, one variable supplies the two calls and
also a bare use at its entire old polymorphic type. -/
private theorem combined_typed (operand : F1.HasType [] (context 1) guarded Q)
    (recover : Serves Q P) :
    F1.HasType [] (context 1) combined (.arr (.arr W (.arr U (.arr P U))) U) := by
  let k := Ty.arr W (.arr U (.arr P U))
  have kQ := F1.Boundary.typing_is_proper operand
  have kk : F1.HasKind [] k .star :=
    .arr kw (.arr ku (.arr (F1.Boundary.typing_is_proper original) ku))
  have f : F1.HasType [] (k :: Q :: context 1) (.var 1) Q := .var rfl kQ
  obtain ⟨left,right⟩ := two_calls f
  have bare : F1.HasType [] (k :: Q :: context 1) (.var 1) P := by
    apply SubjectPreservation.typing_rename recover (fun _ => 1)
    intro i a look
    cases i with
    | zero => cases look; rfl
    | succ => simp at look
  exact .app (.lam kQ (.lam kk (.app (.app (.app (.var rfl kk) left) right) bare))) operand

example : ¬ Conv (dom U) (dom W) := by
  intro cv
  obtain ⟨_,l,r⟩ := ConversionCore.convJoin cv
  have eq := (ConversionNormal.normalStarEq ((ConversionKeys.isNormal_iff (dom U)).mp rfl) l).symm.trans
    (ConversionNormal.normalStarEq ((ConversionKeys.isNormal_iff (dom W)).mp rfl) r)
  exact (by decide : dom U ≠ dom W) eq

example : F1.HasType [] (context 1) (.app Term.identity (.var 0)) bot :=
  .app (.lam kb (.var rfl kb)) (.var rfl kb)

private theorem trace : HeadResultPath.FreePath 1 (.app (.lam (.var 2)) xx) :=
  .beta (.outer (by decide))

-- Both calls and the bare lookup use one declaration of the original guarded lambda.
example : F1.HasType [] (context 1) combined (.arr (.arr W (.arr U (.arr P U))) U) := by
  obtain ⟨new,replay⟩ := QuantifiedCallResult.strengthen (qs := [.star])
    (a := dom (.var 0)) (s := .var 0) trace original
  exact combined_typed new (replay P (.var rfl (F1.Boundary.typing_is_proper original)))

-- Dropping the free-result trace would in particular have to strengthen the identity.
example : F1.HasType [] [] Term.identity U ∧
    ¬ HasType [] [] Term.identity (QuantifiedCallResult.scheme [.star] (.var 0)) :=
  ⟨F1.polymorphicIdentity, fun h => QuantifiedCallResult.no_identity h (by simp) (.refl _)⟩

-- Here F is a unary type constructor and X is a proper type. The domain
-- F X uses both binders, which the fresh result must leave in scope.
private abbrev unary := Kind.arr .star .star
private abbrev probe := Ty.app (.var 1) (.var 0)

example : F1.HasType [] (context 1) (.lam (.var 1))
    (QuantifiedCallResult.scheme [.star,unary] probe) := by
  have kp : F1.HasKind [.star,unary] probe .star := .app (.var rfl) (.var rfl)
  have body : F1.HasType [.star,unary] [probe,bot] (.var 1) probe :=
    .inst (.var rfl kb) kp
  have src : F1.HasType [] (context 1) (.lam (.var 1))
      (OpenObservations.quantify [.star,unary] (.arr probe probe)) :=
    .gen (.gen (.lam kp body))
  exact (QuantifiedCallResult.strengthen (HeadResultPath.FreePath.outer (by decide : 1 ≤ 1)) src).1

end FlexiblePrefixReview
