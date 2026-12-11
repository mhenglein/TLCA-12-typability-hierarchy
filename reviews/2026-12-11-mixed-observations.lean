import FrontierResearch.Lowering.MixedSchemeTrace
import FrontierResearch.Lowering.MixedSchemeClients
import FrontierResearch.Lowering.MixedConstructorBoundary
import FrontierResearch.Lowering.TransportRead

/-! A check against the same source scheme and raw term as the older
counterexample. Here the choices for H I and H (λZ.X) are kept through X:=U. -/
namespace MixedObservationReview
open FrontierResearch FrontierResearch.Problem5 FrontierResearch.Problem5.Omega
open FrontierResearch.Lowering MixedSchemeTransport

-- In de Bruijn order the body sees S, A, X.
private def body : Ty := .arr (.var 1) (.app (.var 0) (.var 2))
private abbrev u := Rigid.unitTy
private def later := body.subst (liftSub (liftSub (FiniteClients.oneSub u)))
private theorem body_kind :
    F1.HasKind [Rigid.unary,.star,.star] body .star :=
  .arr (.var rfl) (.app (.var rfl) (.var rfl))

example : Conv (.all .star (source body)) TransportBoundary.domain :=
  .all (.all (.arr .refl (ConstantQueries.backward_query (.var 0) (.var 1))))

example : Conv (source later) TransportBoundary.range :=
  .all (.arr .refl (ConstantQueries.backward_query (.var 0) u))

-- One assumption provides the original C029 lookup at either level of X.
example : HasType [] [slots later] (.var 0) TransportBoundary.range := by
  have kl : HasKind [] (slots later) .star :=
    .all (.all (.arr (.var rfl) (.app (.var rfl) (.all (.arr (.var rfl) (.var rfl))))))
  have kr : HasKind [] TransportBoundary.range .star := by
    cases LocalKinding.proper TransportBoundary.trace.typing with | arr _ h => exact h
  exact .conv (recover (b := later) (.var rfl kl))
    (.all (.arr .refl (ConstantQueries.backward_query (.var 0) u)))
    kr

-- On the earlier translation of these exact source types, *every* target term
-- fails. With the same two slots under both quantifiers, identity itself works.
example : HasType [] [] Term.identity (.arr TransportBoundary.domain TransportBoundary.range) ∧
    F1.HasType [] [] Term.identity (.arr (.all .star (slots body)) (slots later)) ∧
    (∀ m, ¬ F1.HasType [] [] m (.arr TransportBoundary.targetDomain TransportBoundary.targetRange)) := by
  have ku : F1.HasKind [] u .star := .all (.arr (.var rfl) (.var rfl))
  exact ⟨TransportBoundary.trace.typing, (pass_instance body_kind ku).2,
    TransportBoundary.no_target_arrow⟩

private abbrev hi := Rigid.high
private abbrev un := Rigid.unary
private abbrev fixed := Ty.app (.var 1) Conversion.identity
private abbrev varying := ConstantQueries.observe (.var 1) (.var 0)
private abbrev application := Term.lam (.lam (.app (.var 1) (.var 0)))

private theorem kfixed : HasKind [.star,hi] fixed .star := .app (.var rfl) (.abs (.var rfl))
private theorem kvarying : HasKind [.star,hi] varying .star := .app (.var rfl) (.abs (.var rfl))

-- Here H is outermost. The source abstraction really consumes its argument
-- at H I and returns H (λZ.X), with X bound locally in the same declaration.
private def producer : OmegaTrace.Trace [hi] [] application
    (.all .star (.arr (.arr fixed varying) (.arr fixed varying))) :=
  .gen (.lam (.arr kfixed kvarying) (.lam kfixed
    (.app (.var (i := 1) rfl (.arr kfixed kvarying)) (.var rfl kfixed))))

private theorem accepted : MixedSchemeTrace.check [] [] producer = true := by
  apply (MixedSchemeTrace.check_iff producer rfl).mpr
  have fixedRep : SlotTrace.Represents (MixedSchemeTrace.basis []) [.star] (.var 2) fixed .star :=
    ⟨.var rfl,.refl⟩
  have varRep : SlotTrace.Represents (MixedSchemeTrace.basis []) [.star]
      (.app (.var 1) (.var 0)) varying .star :=
    ⟨.app (.var rfl) (.var rfl),ConversionKeys.passes_conv 2 _⟩
  exact ⟨inferInstance,⟨_,.arr fixedRep.kind varRep.kind,.arr fixedRep.compare varRep.compare⟩,
    ⟨_,fixedRep⟩,⟨_,varRep⟩,trivial,trivial⟩

#guard MixedSchemeTrace.check [] [] producer

example : ∃ p, F1.HasType [] [] application p ∧
    HasType [] [p] (.var 0) (.all hi (.all .star (.arr (.arr fixed varying) (.arr fixed varying)))) ∧
    ∀ {d t}, F1.FirstContext d → F1.HasKind d t .star →
      HasType d [.all hi (.all .star (.arr (.arr fixed varying) (.arr fixed varying)))] (.var 0) t →
      F1.HasType d [p] (.var 0) t :=
  MixedSchemeTrace.uniform (tail := []) trivial producer accepted

private theorem live : HasKind [un,hi] (.app (.var 1) (.var 0)) .star := .app (.var rfl) (.var rfl)

private theorem key_in_three (h : HasKind d t k)
    (hn : ConversionKeys.isNormal (ConversionKeys.passes 3 t) = true) :
    (ConversionKeys.key h).val = ConversionKeys.passes 3 t :=
  LocalKinding.key_of_normal h ((ConversionKeys.isNormal_iff _).mp hn) (ConversionKeys.passes_conv 3 t)

-- A free unary G has neither the fixed shape I nor the constant shape λZ.X.
example : MixedSchemeImage.accepts [un] live = false := by
  have decoded : MixedSchemeImage.candidate [un] live = .app (.var 1) (.app (.var 0) (.var 2)) := by
    unfold MixedSchemeImage.candidate
    rw [key_in_three _ (by decide)]
    rfl
  cases h : MixedSchemeImage.accepts [un] live with
  | false => rfl
  | true =>
    have cv := (MixedSchemeImage.candidate_correct [un] live h).2
    rw [decoded] at cv
    let back := (Ty.app (.var 1) (.app (.var 0) (.var 2))).subst (liftSub interpret)
    have normal : ConversionNormal.BetaNormal (ConversionKeys.passes 2 back) :=
      (ConversionKeys.isNormal_iff _).mp (by decide)
    have apart : ConversionKeys.passes 2 back ≠ .app (.var 1) (.var 0) := by decide
    exact (apart (ObserverPairs.same_normal normal ((ConversionKeys.isNormal_iff _).mp (by decide))
      ((ConversionKeys.passes_conv 2 back).sym.trans cv))).elim

#guard !MixedSchemeImage.accepts [un] live

-- The actual instantiation argument has unary kind. Bare S and its expansion
-- can encode the same argument, and either suffices in the replayed inst rule.
private abbrev gu := Ty.app (.var 0) u
private theorem kgu : HasKind [un,hi] gu .star := .app (.var rfl) (.all (.arr (.var rfl) (.var rfl)))
private theorem kuArg : HasKind [hi] (ConstantQueries.backwardHead (.var 0)) un :=
  MixedSchemeTransport.valid [] (i := 0) rfl
private def unaryCall : OmegaTrace.Trace [hi] [] Term.identity
    (instantiate (.arr gu gu) (ConstantQueries.backwardHead (.var 0))) :=
  .inst (.gen (.lam kgu (.var rfl kgu))) kuArg

example : MixedSchemeTrace.check [] [] unaryCall = true := by
  have atom : SlotTrace.Represents (MixedSchemeTrace.basis []) [un] gu gu .star :=
    ⟨.app (.var rfl) (.all (.arr (.var rfl) (.var rfl))),.refl⟩
  have arg : SlotTrace.Represents (MixedSchemeTrace.basis []) [] (.var 0)
      (ConstantQueries.backwardHead (.var 0)) un := ⟨.var rfl,.refl⟩
  apply (MixedSchemeTrace.check_iff unaryCall rfl).mpr
  exact ⟨⟨_,.arr atom.kind atom.kind,.arr atom.compare atom.compare⟩,⟨_,arg⟩,
    inferInstance,⟨_,atom⟩,trivial⟩

#guard MixedSchemeTrace.check [] [] unaryCall

-- No constructor in any outer context can answer the two probes independently.
example {t : Ty} {tail : List Kind} (h : HasKind (un :: .star :: tail) t hi) :
    ¬ (Conv (.app t Conversion.identity) (.var 1) ∧
      Conv (.app t (.abs .star (.var 2))) (.app (.var 0) (.var 1))) :=
  MixedConstructorBoundary.no_mixed_with_parameters h

-- The unreduced two-call program has the same proper result in both calculi.
example :
    let program := Term.app (.lam IdentityClientTraces.twoUseBody) MixedSchemeClients.supplier
    let left := MixedSchemeClients.request false
    let right := MixedSchemeClients.request true
    let result := Ty.arr (.arr left (.arr right u)) u
    HasType [] [] program result ∧ F1.HasType [] [] program result ∧ ¬ Conv left right :=
  MixedSchemeClients.whole_program

end MixedObservationReview
