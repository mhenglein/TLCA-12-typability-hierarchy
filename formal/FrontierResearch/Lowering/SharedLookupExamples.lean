import FrontierResearch.Lowering.SharedLookup
import FrontierResearch.Lowering.ProducerExpansion

/-! Two incomparable demands from one higher-order declaration. The
one-observation exchange supplies a single inhabited first-order replacement. -/
namespace FrontierResearch.Lowering.SharedLookupExamples

open Problem5 Problem5.Omega OmegaTrace LocalReduction ExactLookup
open LookupNormalForm ConversionNormal LocalKinding

private abbrev U := Rigid.unitTy
private abbrev X := Ty.arr U U
private abbrev Y := Ty.arr X X
private abbrev expr := Ty.arr (.var 0) (.var 0)
private abbrev scheme := SingleObservation.high Rigid.unary AnchoredConsumer.inputTy expr

private theorem ku : F1.HasKind [] U .star := .all (.arr (.var rfl) (.var rfl))
private theorem kx : F1.HasKind [] X .star := .arr ku ku
private theorem input_kind : HasKind [] AnchoredConsumer.inputTy Rigid.unary := .abs (.var rfl)
private theorem ke : F1.HasKind [.star] expr .star := .arr (.var rfl) (.var rfl)
private theorem ks : HasKind [] scheme .star :=
  SingleObservation.high_kind input_kind (F1.Embedding.hasKind_embed ke)

private def demand (t : Ty) (kt : F1.HasKind [] t .star) : Trace [] [scheme] (.var 0) (.arr t t) := by
  let arg : HasKind [] (.abs Rigid.unary t) Rigid.high :=
    .abs (F1.Embedding.hasKind_embed (Shared.closed_kind kt))
  let inst := Trace.inst (Trace.var (g := [scheme]) (i := 0) rfl ks) arg
  have cv : Conv (.app (.abs Rigid.unary t) AnchoredConsumer.inputTy) t := by
    have beta : Conv (.app (.abs Rigid.unary t) AnchoredConsumer.inputTy)
        (instantiate t AnchoredConsumer.inputTy) := .beta
    have same := Shared.closed_sub kt (FiniteClients.oneSub AnchoredConsumer.inputTy)
    change instantiate t AnchoredConsumer.inputTy = t at same
    rwa [same] at beta
  exact .conv inst (.arr cv cv) (F1.Embedding.hasKind_embed (.arr kt kt))

private theorem arrow_elim (e : Elim d (.arr a b) t) : Conv (.arr a b) t := by
  induction e with
  | base => exact .refl
  | inst _ _ ih => exact (NormalInversion.arrow_not_all ih).elim
  | conv _ cv _ ih => exact ih.trans cv

/-- Between two arrow types a variable lookup can only convert the given type. -/
theorem arrow_lookup (use : HasType d [Ty.arr a b] (.var 0) (.arr s t)) :
    Conv (.arr a b) (.arr s t) := by
  cases of_hasType use rfl (by rfl) with
  | elim e => exact arrow_elim e
  | gen _ cv _ => exact (NormalInversion.arrow_not_all cv.sym).elim

/-- Both requests come from true high-kind instantiations. Neither endofunction
type supplies the other, even in Fω. Their common F₁ declaration is U. -/
theorem incomparable_clients :
    prefixOK ks = false ∧ HasType [] [] Term.identity scheme ∧
    AnchoredConsumer.highCount (demand U ku) = 1 ∧ AnchoredConsumer.highCount (demand X kx) = 1 ∧
    HasType [] [scheme] (.var 0) X ∧ HasType [] [scheme] (.var 0) Y ∧
    (¬ HasType [] [X] (.var 0) Y) ∧ (¬ HasType [] [Y] (.var 0) X) ∧
    F1.HasType [] [] Term.identity U ∧ F1.HasType [] [U] (.var 0) X ∧
    F1.HasType [] [U] (.var 0) Y := by
  have atom : BetaNormal (.app (.var 0) AnchoredConsumer.inputTy) :=
    .app .var (.abs .var) (by intro _ _ eq; cases eq)
  have normal : BetaNormal scheme := .all (.arr atom atom)
  have rejected : prefixOK ks = false := by unfold prefixOK; rw [key_of_normal _ normal .refl]; rfl
  have supplier := (SingleObservation.typing_iff input_kind (F1.Embedding.hasKind_embed ke)).mpr
    (F1.Embedding.hasType_embed F1.polymorphicIdentity)
  have ⟨val, clients⟩ := SharedLookup.single_observation (d := []) (g := []) trivial (by simp)
    input_kind ke supplier
  have nx : BetaNormal X := .arr (.all (.arr .var .var)) (.all (.arr .var .var))
  have ne : ¬ Conv X Y := fun eq => (by decide : X ≠ Y) (ObserverPairs.same_normal nx (.arr nx nx) eq)
  exact ⟨rejected,supplier,rfl,rfl,(demand U ku).typing,(demand X kx).typing,
    fun h => ne (arrow_lookup h),fun h => ne (arrow_lookup h).sym,
    val,clients kx (demand U ku).typing,clients (.arr kx kx) (demand X kx).typing⟩

open ProducerExpansion SchemeObservation

private abbrev evaluatedProjection : Ty :=
  .arr (.var 0) (.arr (.arr (.var 0) (.var 0)) (.var 0))

private theorem eval_kind : F1.HasKind [.star] evaluatedProjection .star := by
  have k : F1.HasKind [.star] (.var 0) .star := .var rfl
  exact .arr k (.arr (.arr k k) k)

/-- In a context with a proper variable α, apply each input constructor to α.
The two observations are α and α→α, and a single use of the high binder
requests the exact type α→(α→α)→α. -/
private def evalDemand :
    Trace [.star] [source twoInput twoExpr] (.var 0) evaluatedProjection := by
  let eval : Ty := .abs Rigid.unary (.app (.var 0) (.var 1))
  have keval : HasKind [.star] eval Rigid.high := .abs (.app (.var rfl) (.var rfl))
  have atI : Conv (.app eval (twoInput 0)) (.var 0) := .trans .beta .beta
  have atD : Conv (.app eval (twoInput 1)) (.arr (.var 0) (.var 0)) := .trans .beta .beta
  have schemeKind : HasKind [.star] (source twoInput twoExpr) .star :=
    ProducersSyntax.omega_closed (LocalKinding.proper normalProjection_source)
  have inst := Trace.inst (Trace.var (i := 0) (g := [source twoInput twoExpr]) rfl schemeKind) keval
  exact .conv inst (.arr atI (.arr atD atI)) (F1.Embedding.hasKind_embed eval_kind)

/-- The same non-normal supplier and open client can share the two-slot F₁
scheme. The source request observes two distinct closed constructors, with
different results, in a single higher-order instantiation. -/
theorem two_observation_client :
    SingleRedex.redexes expandedProducer = 1 ∧
    HasType [] [] expandedProducer (source twoInput twoExpr) ∧
    F1.HasType [] [] expandedProducer (independent 2 twoExpr) ∧
    AnchoredConsumer.highCount evalDemand = 1 ∧
    HasType [.star] [source twoInput twoExpr] (.var 0) evaluatedProjection ∧
    F1.HasType [.star] [independent 2 twoExpr] (.var 0) evaluatedProjection := by
  have kinds (i : Fin 2) : HasKind [] (twoInput i) Finite.unaryKind := by
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
    · exact .abs (.var rfl)
    · exact .abs (.arr (.var rfl) (.var rfl))
  have request := SharedLookup.finite_clients kinds
    (F1.Boundary.typing_is_proper expandedProducer_first)
    (show F1.FirstContext [.star] from ⟨inferInstance, trivial⟩) eval_kind evalDemand.typing
  exact ⟨expandedProducer_redexes, expandedProducer_source, expandedProducer_first,
    rfl, evalDemand.typing, request⟩

end FrontierResearch.Lowering.SharedLookupExamples
