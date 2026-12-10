import FrontierResearch.Lowering.PrefixLowering
import FrontierResearch.Lowering.ComputedInstanceControls

/-! A closed program with two higher-order instantiations at a locally bound
computed call. The identity supplies the actual argument to the outer binder. -/
namespace FrontierResearch.Lowering.PrefixExamples

open Problem5 Problem5.Omega OmegaTrace LocalReduction ExactLookup
open ConversionCore ConversionNormal ConversionKeys LocalKinding
open AnchoredConsumer (highCount)
open FreeHeadLowering (bottom)

private abbrev U := Rigid.unitTy
private abbrev A := Ty.arr U (.arr U U)
private abbrev F := Ty.arr bottom bottom
private abbrev call := Term.app (.var 1) (.var 0)
private abbrev scheme := Ty.all Rigid.high (.app (.var 0) AnchoredConsumer.inputTy)

private theorem ku : F1.HasKind [] U .star := .all (.arr (.var rfl) (.var rfl))
private theorem kz : F1.HasKind [] bottom .star := .all (.var rfl)
private theorem kA : F1.HasKind [] A .star := .arr ku (.arr ku ku)
private theorem kscheme : HasKind [] scheme .star := .all (.app (.var rfl) (.abs (.var rfl)))

private def pivot : Trace [] [bottom,F] call bottom :=
  .app (.var (i := 1) rfl (F1.Embedding.hasKind_embed (.arr kz kz)))
    (.var rfl (F1.Embedding.hasKind_embed kz))

private def expose : Trace [] [bottom,F] call scheme := .inst pivot kscheme

/-- An ordinary instantiation selects the high universal; a second genuine
higher-kind instantiation applies its constructor to the type-level identity. -/
private def useAt (t : Ty) (kt : F1.HasKind [] t .star) : Trace [] [bottom,F] call t := by
  let op : HasKind [] (.abs Rigid.unary t) Rigid.high := .abs
    (F1.Embedding.hasKind_embed (Shared.closed_kind kt))
  let applied := Trace.inst expose op
  have cv : Conv ((Ty.abs Rigid.unary t).app AnchoredConsumer.inputTy) t := by
    have b : Conv ((Ty.abs Rigid.unary t).app AnchoredConsumer.inputTy)
        (instantiate t AnchoredConsumer.inputTy) := .beta
    have same := Shared.closed_sub kt (FiniteClients.oneSub AnchoredConsumer.inputTy)
    change instantiate t AnchoredConsumer.inputTy = t at same
    rwa [same] at b
  exact .conv applied cv (F1.Embedding.hasKind_embed kt)

/-- (λf.λx.(f x) (f x)) I. Both calls use the same local declaration. -/
def program : Term := .app (.lam (.lam (.app call call))) Term.identity

def source : Trace [] [] program (.arr bottom A) :=
  .app (.lam (F1.Embedding.hasKind_embed (.arr kz kz)) (.lam (F1.Embedding.hasKind_embed kz)
    (.app (useAt (.arr U A) (.arr ku kA)) (useAt U ku))))
    (.lam (F1.Embedding.hasKind_embed kz) (.var rfl (F1.Embedding.hasKind_embed kz)))

private theorem pivot_ok : PrefixLowering.supported pivot = true := by
  change lowPrefix (key (F1.Embedding.hasKind_embed kz)).val = true
  rw [key_of_normal _ (show BetaNormal bottom from .all .var) .refl]
  rfl

private theorem use_ok (t : Ty) (kt : F1.HasKind [] t .star) :
    PrefixLowering.admissible (useAt t kt) = true := by
  have ok : PrefixLowering.admissible expose = true := rfl
  have sup : PrefixLowering.supported expose = true :=
    Bool.or_eq_true_iff.mpr (Or.inl pivot_ok)
  change ((PrefixLowering.admissible expose && (_ || PrefixLowering.supported expose || _)) || _) = true
  simp [ok,sup]

/-- The old free-head test rejects the closed program. The new test preserves
the full judgment despite two distinct higher-order constructor arguments. -/
theorem local_calls :
    highCount source = 2 ∧
    ComputedInstanceControls.highArguments source =
      [.abs Rigid.unary (.arr U A), .abs Rigid.unary U] ∧
    (.abs Rigid.unary (.arr U A) : Ty) ≠ .abs Rigid.unary U ∧
    firstOnly source = false ∧ FreeHeadLowering.admissible 0 source = false ∧
    PrefixLowering.admissible source = true ∧ F1.HasType [] [] program (.arr bottom A) := by
  have ok : PrefixLowering.admissible source = true := by
    change ((PrefixLowering.admissible (useAt (.arr U A) (.arr ku kA)) &&
      PrefixLowering.admissible (useAt U ku)) && true) = true
    simp [use_ok]
  exact ⟨rfl,rfl,by decide,rfl,rfl,ok,PrefixLowering.exact_typing source ok trivial
    (by simp [SubjectPreservation.WellFormed]) (.arr kz kA)⟩

/-- Moving the same higher-order binder below an arrow makes every lookup
replayable, although the declaration still has no F₁ representative. The
identity inhabits the declaration, so the example has a closed producer. -/
theorem buried_binder :
    let decl := Ty.arr scheme scheme
    let kd : HasKind [] decl .star := .arr kscheme kscheme
    prefixOK kd = true ∧ Representability.canRepresent kd = false ∧
      HasType [] [] Term.identity decl := by
  have ns : BetaNormal scheme := .all (.app .var (.abs .var) (by intro _ _ eq; cases eq))
  have eq := key_of_normal (HasKind.arr kscheme kscheme) (.arr ns ns) (.refl)
  change lowPrefix (key _).val = true ∧ Representability.canRepresent _ = false ∧ _
  unfold Representability.canRepresent
  rw [eq]
  exact ⟨rfl,rfl,.lam kscheme (.var rfl kscheme)⟩

private theorem normalScheme : BetaNormal scheme :=
  .all (.app .var (.abs .var) (by intro _ _ eq; cases eq))

/-- The same high scheme at a free variable crosses the boundary for fixed
declarations. Changing free declarations, as in C074, can still succeed. -/
theorem rejected_fixed_call :
    let arg : HasKind [] (.abs Rigid.unary U) Rigid.high :=
      .abs (F1.Embedding.hasKind_embed (Shared.closed_kind ku))
    let site := Trace.inst (Trace.var (g := [scheme]) (i := 0) rfl kscheme) arg
    prefixOK kscheme = false ∧ PrefixLowering.admissible site = false ∧
      FreeHeadLowering.admissible 0 site = true := by
  have same := key_of_normal kscheme normalScheme .refl
  have bad : prefixOK kscheme = false := by unfold prefixOK; rw [same]; rfl
  refine ⟨bad,?_,rfl⟩
  change ((true && (false || prefixOK kscheme || false)) || _) = false
  rw [bad]
  -- The remaining source-variable test reads the identical declaration.
  change prefixOK kscheme = false
  exact bad

/-- An outer constructor redex can hide a high universal. The test must run
on the normal form, even when the written type starts with an application. -/
theorem normalization_matters :
    let wrapped := Ty.app (.abs .star scheme) U
    let kd : HasKind [] wrapped .star := .app (.abs (.all (.app (.var rfl) (.abs (.var rfl)))))
      (F1.Embedding.hasKind_embed ku)
    lowPrefix wrapped = true ∧ prefixOK kd = false := by
  dsimp only
  constructor
  · rfl
  · unfold prefixOK
    rw [key_of_normal _ normalScheme (show Conv (.app (.abs .star scheme) U) scheme from .beta)]
    rfl

end FrontierResearch.Lowering.PrefixExamples
