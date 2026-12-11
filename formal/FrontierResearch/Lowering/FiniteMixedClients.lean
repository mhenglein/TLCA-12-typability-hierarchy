import FrontierResearch.Lowering.FiniteMixedTrace
import FrontierResearch.Lowering.MixedSchemeClients

/-! A concrete finite mixed client for issue #109.

The source observer is H : (★ → ★) → ★.  The producer below uses the same H
at I = λZ.Z, D = λZ.Z → Z, and at λZ.X.  The finite mixed decoder keeps one
slot for each fixed arrow tree and one ordinary unary slot for the live X
family.  The last theorems replay two different X calls in one closed client.
-/
namespace FrontierResearch.Lowering.FiniteMixedClients

open Problem5 Problem5.Omega
open OmegaTrace IdentityClientTraces
open FiniteMixedMarks FiniteMixedInterpretation FiniteMixedTrace MixedProbe

private abbrev U : Ty := Rigid.unitTy
private abbrev V : Ty := Ty.arr U U
private abbrev I : Ty := Ty.abs .star (.var 0)
private abbrev D : Ty := Ty.abs .star (.arr (.var 0) (.var 0))
private abbrev supplier : Term := Term.lam (.lam (.app (.var 1) (.var 0)))

/- This body is under the kind context X, H. -/
private abbrev hI : Ty := .app (.var 1) I
private abbrev hD : Ty := .app (.var 1) D
private abbrev hX : Ty := .app (.var 1) (.abs .star (.var 1))
private abbrev result : Ty := .arr hD hX
private abbrev function : Ty := .arr hI result
private abbrev body : Ty := .arr function (.arr hI result)
private abbrev sourceType : Ty := .all .star body
private abbrev original : Ty := .all Rigid.high sourceType

private def family : Family where
  trees := [.var 0, .arr (.var 0) (.var 0)]
  tree := by
    intro t ht
    simp at ht
    rcases ht with rfl | rfl
    · exact .var
    · exact .arr .var .var
  nodup := by decide

private theorem f1_kU : F1.HasKind [] U .star :=
  .all (.arr (.var rfl) (.var rfl))

private theorem f1_kV : F1.HasKind [] V .star :=
  .arr f1_kU f1_kU

private theorem kI (d : List Kind) : HasKind d I Rigid.unary :=
  .abs (.var rfl)

private theorem kD (d : List Kind) : HasKind d D Rigid.unary :=
  .abs (.arr (.var rfl) (.var rfl))

private theorem kH : HasKind [] (.abs Rigid.unary (.app (.var 0) U)) Rigid.high := by
  exact .abs (.app (.var rfl) (ProducersSyntax.omega_closed
    (F1.Embedding.hasKind_embed f1_kU)))

private def producerBody :
    Trace [.star, Rigid.high] [] supplier body := by
  have kX : HasKind [.star, Rigid.high] (.var 0) .star := .var rfl
  have kI' : HasKind [.star, Rigid.high] I Rigid.unary :=
    ProducersSyntax.omega_closed (kI [])
  have kD' : HasKind [.star, Rigid.high] D Rigid.unary :=
    ProducersSyntax.omega_closed (kD [])
  have kH' : HasKind [.star, Rigid.high] (.var 1) Rigid.high := .var rfl
  have kA : HasKind [.star, Rigid.high] hI .star := .app kH' kI'
  have kB : HasKind [.star, Rigid.high] hD .star := .app kH' kD'
  have kC : HasKind [.star, Rigid.high] hX .star :=
    .app kH' (.abs (.var rfl))
  have kR : HasKind [.star, Rigid.high] result .star := .arr kB kC
  have kF : HasKind [.star, Rigid.high] function .star := .arr kA kR
  have hf : Trace [.star, Rigid.high] [hI, function] (.var 1) function :=
    .var rfl kF
  have hx : Trace [.star, Rigid.high] [hI, function] (.var 0) hI :=
    .var rfl kA
  exact .lam kF (.lam kA (.app hf hx))

private def producer : Trace [Rigid.high] [] supplier sourceType :=
  .gen producerBody

theorem producer_typing : HasType [Rigid.high] [] supplier sourceType :=
  producer.typing

private abbrev basis := MixedProbe.basis (FiniteMixedTrace.specification family [])

private theorem fits_hI : SlotTrace.Fits basis [.star] hI .star := by
  refine ⟨.var 2, .var rfl, ?_⟩
  change Conv (FiniteClients.liftSubN 1
    (FiniteMixedInterpretation.interpret family.trees) 2) hI
  exact .refl

private theorem fits_hD : SlotTrace.Fits basis [.star] hD .star := by
  refine ⟨.var 3, .var rfl, ?_⟩
  change Conv (FiniteClients.liftSubN 1
    (FiniteMixedInterpretation.interpret family.trees) 3) hD
  exact .refl

private theorem fits_hX : SlotTrace.Fits basis [.star] hX .star := by
  refine ⟨.app (.var 1) (.var 0), .app (.var rfl) (.var rfl), ?_⟩
  change Conv (.app (ConstantQueries.backwardHead (.var 1)) (.var 0)) hX
  exact ConstantQueries.backward_query (.var 1) (.var 0)

private theorem fits_result : SlotTrace.Fits basis [.star] result .star := by
  refine ⟨.arr (.var 3) (.app (.var 1) (.var 0)),
    .arr (.var rfl) (.app (.var rfl) (.var rfl)), ?_⟩
  change Conv (.arr (FiniteClients.liftSubN 1
      (FiniteMixedInterpretation.interpret family.trees) 3)
      (.app (ConstantQueries.backwardHead (.var 1)) (.var 0))) result
  exact .arr .refl (ConstantQueries.backward_query (.var 1) (.var 0))

private theorem fits_function : SlotTrace.Fits basis [.star] function .star := by
  refine ⟨.arr (.var 2) (.arr (.var 3) (.app (.var 1) (.var 0))),
    .arr (.var rfl) (by exact .arr (.var rfl) (.app (.var rfl) (.var rfl))), ?_⟩
  change Conv (.arr (FiniteClients.liftSubN 1
      (FiniteMixedInterpretation.interpret family.trees) 2)
      (.arr (FiniteClients.liftSubN 1
        (FiniteMixedInterpretation.interpret family.trees) 3)
        (.app (ConstantQueries.backwardHead (.var 1)) (.var 0)))) function
  exact .arr .refl (.arr .refl (ConstantQueries.backward_query (.var 1) (.var 0)))

theorem finite_check :
    MixedProbe.check (FiniteMixedTrace.specification family []) [] producer = true := by
  rw [MixedProbe.check_iff (FiniteMixedTrace.specification family []) producer rfl]
  simp [producer, producerBody, SlotTrace.Admits]
  exact ⟨inferInstance, fits_function, fits_hI, fits_result⟩

theorem finite_supplier :
    ∃ p, F1.HasType [] [] supplier p ∧ HasType [] [p] (.var 0) original := by
  obtain ⟨p, supply, back, _⟩ :=
    MixedProbe.uniform (FiniteMixedTrace.specification family [])
      (FiniteMixedInterpretation.first_context family.trees trivial)
      producer finite_check
  exact ⟨p, supply, back⟩

private abbrev request (x : Ty) : Ty :=
  .arr (.arr U (.arr V x)) (.arr U (.arr V x))

private theorem source_supplier_closed : HasType [] [] supplier original :=
  .gen producer.typing

private theorem kRequest (x : Ty) (kx : F1.HasKind [] x .star) :
    F1.HasKind [] (request x) .star := by
  exact .arr (.arr f1_kU (.arr f1_kV kx)) (.arr f1_kU (.arr f1_kV kx))

/-- Under H(F) = F U the three observations become U, U→U, and X.
X is selected only after applying the source declaration to H. -/
private def choice (second : Bool) : Ty := if second then V else U

private theorem source_call (second : Bool) :
    HasType [] [original] (.var 0) (request (choice second)) := by
  have kx : F1.HasKind [] (choice second) .star := by
    cases second <;> first | exact f1_kU | exact f1_kV
  have start : HasType [] [original] (.var 0) original := .var rfl (LocalKinding.proper source_supplier_closed)
  have call := HasType.inst (.inst start kH) (F1.Embedding.hasKind_embed kx)
  apply HasType.conv call _ (F1.Embedding.hasKind_embed (kRequest _ kx))
  cases second <;> exact ConversionKeys.passes_conv 4 _

theorem calls :
    HasType [] [original] (.var 0) (request U) ∧ HasType [] [original] (.var 0) (request V) :=
  ⟨source_call false, source_call true⟩

/-- The same marked variable supplies both requests in one closed continuation.
The two requests differ only in X, while H is the one fixed source declaration. -/
theorem source_trace :
    ∃ v : Trace [] [original] twoUseBody
        (.arr (.arr (request U) (.arr (request V) U)) U),
      Covered 0 v [request U, request V] := by
  exact IdentityClientTraces.two_uses (LocalKinding.proper source_supplier_closed)
    (kRequest U f1_kU) (kRequest V f1_kV) f1_kU calls.1 calls.2

/-- One finite supplier declaration is enough for both source requests. -/
theorem whole_program :
    ∃ p, F1.HasType [] [] supplier p ∧
      F1.HasType [] [p] twoUseBody
        (.arr (.arr (request U) (.arr (request V) U)) U) ∧
      HasType [] [] (Term.app (.lam twoUseBody) supplier)
        (.arr (.arr (request U) (.arr (request V) U)) U) ∧
      F1.HasType [] [] (Term.app (.lam twoUseBody) supplier)
        (.arr (.arr (request U) (.arr (request V) U)) U) ∧
      ¬ Conv (request U) (request V) := by
  obtain ⟨p, supply, back⟩ := finite_supplier
  obtain ⟨v, cover⟩ := source_trace
  obtain ⟨bodyLow, higher, lower⟩ :=
    UniformClients.whole supply back v cover trivial
  refine ⟨p, supply, bodyLow, higher, lower, ?_⟩
  intro eq
  exact (by decide : request U ≠ request V)
    (ObserverPairs.same_normal
      ((ConversionKeys.isNormal_iff _).mp (by decide))
      ((ConversionKeys.isNormal_iff _).mp (by decide)) eq)

/-- Give an additional proper slot A the fixed input λZ.U while keeping
S X for all constant inputs. Both source meanings use the same H. -/
def overlapping : Nat → Ty
  | 0 => ConstantQueries.backwardHead (.var 0)
  | 1 => ConstantQueries.observe (.var 0) U
  | j+2 => .var (j+1)

/-- At X=U, A and S U become convertible in the source. They are distinct
proper beta-normal types in the proposed lower context. -/
theorem separate_constant_collides :
    LocalSubstitution.Valid [Rigid.unary,.star] [Rigid.high] overlapping ∧
    F1.HasKind [Rigid.unary,.star] (.var 1) .star ∧
    F1.HasKind [Rigid.unary,.star] (.app (.var 0) U) .star ∧
    Conv ((Ty.var 1).subst overlapping) ((Ty.app (.var 0) U).subst overlapping) ∧
    ¬ Conv (.var 1) (.app (.var 0) U) := by
  refine ⟨?_,.var rfl,.app (.var rfl) (Shared.closed_kind f1_kU),?_,?_⟩
  · intro i k h
    cases i with
    | zero => cases h; exact .abs (.app (.var (i := 1) rfl) (.abs (.var (i := 1) rfl)))
    | succ j =>
      cases j with
      | zero => cases h; exact .app (.var rfl) (.abs (F1.Embedding.hasKind_embed (Shared.closed_kind f1_kU)))
      | succ j => simp at h
  · exact (ConstantQueries.backward_query (.var 0) U).sym
  · intro eq
    exact (by decide : (Ty.var 1) ≠ .app (.var 0) U)
      (ObserverPairs.same_normal .var ((ConversionKeys.isNormal_iff _).mp (by decide)) eq)

end FrontierResearch.Lowering.FiniteMixedClients
