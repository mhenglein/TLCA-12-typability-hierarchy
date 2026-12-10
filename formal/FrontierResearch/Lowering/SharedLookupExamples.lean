import FrontierResearch.Lowering.SharedLookup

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

private theorem arrow_lookup (use : HasType d [Ty.arr a b] (.var 0) (.arr s t)) :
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

end FrontierResearch.Lowering.SharedLookupExamples
