import FrontierResearch.Lowering.CallDichotomy
import FrontierResearch.Lowering.BottomCalls

/-! The original free-head question has a negative answer. Check both
typings of the supplier, the positive typing of the whole program,
the literal beta path, and the obstruction in the full source system. -/
namespace FrontierResearch.Lowering.BottomCounterexample
open Problem5 Problem5.Omega Subject FreeHeadLowering CriticalDemands FreeOperand
open BottomObstruction CallDichotomy

/-- U is the usual polymorphic type of the identity. -/
def U : Ty := .all .star (.arr (.var 0) (.var 0))

private theorem ku : F1.HasKind [] U .star := .all (.arr (.var rfl) (.var rfl))
private theorem kb : F1.HasKind [] bottom .star := .all (.var rfl)
private theorem ident : F1.HasType [] g Term.identity U :=
  .gen (.lam (.var rfl) (.var rfl (.var rfl)))

/-- In one typing the erased call specializes x : U at U itself. -/
theorem at_U : F1.HasType [] g guard (.arr U U) := by
  have x : F1.HasType [] (U :: g) (.var 0) U := .var rfl ku
  have op : F1.HasType [] (U :: g) (.var 0) (.arr U U) := .inst x ku
  exact .lam ku (.app (.lam ku (.var rfl ku)) (.app op x))

/-- A second typing of the same closed lambda passes a bottom argument. -/
theorem at_bot : F1.HasType [] g guard (.arr bottom bottom) := by
  have x : F1.HasType [] (bottom :: g) (.var 0) bottom := .var rfl kb
  have op : F1.HasType [] (bottom :: g) (.var 0) (.arr bottom bottom) :=
    .inst x (.arr kb kb)
  exact .lam kb (.app (.lam kb (.var rfl kb)) (.app op x))

theorem passes : BottomCalls.Passes (.arr bottom bottom) :=
  (BottomCalls.test_iff (.arr kb kb)).mp (.app (.var rfl (.arr kb kb)) (.var rfl kb))

theorem computes_identity : Steps guard Term.identity :=
  .cons (.lam (.beta (.var 1) (.app (.var 0) (.var 0)))) (.refl _)

theorem no_all_calls (h : F1.HasType [] g guard p) (wf : SubjectPreservation.WellFormed [] g) :
    ¬ CallCompatibleIdentity.Calls p := by
  intro calls
  have bad := BottomCalls.no_parameter_calls h wf calls (.refl guard)
  cases bad

/-- f has one declaration U → U. The free z is instantiated at U → U. -/
theorem positive : F1.HasType [] [bottom] program U := by
  have f : F1.HasType [] [.arr U U,bottom] (.var 0) (.arr U U) := .var rfl (.arr ku ku)
  have z : F1.HasType [] [.arr U U,bottom] (.var 1) bottom := .var rfl kb
  have op : F1.HasType [] [.arr U U,bottom] (.var 1) (.arr U U) := .inst z (.arr ku ku)
  exact .app (.lam (.arr ku ku) (.app f (.app op (.app f ident)))) at_U

theorem typable : F1.Typable program :=
  ⟨[],[bottom],U,trivial,by simpa using kb,positive⟩

/-- Contract the outer redex and then erase the self-call in the outer G. -/
theorem computation : Steps program (.app (.var 0) (.app guard Term.identity)) := by
  let v := Term.app (.var 0) (.app guard Term.identity)
  exact .cons (.beta client guard) (.cons (.beta guardBody v)
    (.cons (.beta (rename Nat.succ v) (.app v v)) (.refl _)))

theorem free : ReachesFree program := ⟨_,computation,rfl⟩

/-- Once the two occurrences of G become distinct subterms, the outer
copy can take bottom → bottom while the inner one takes U → U. -/
theorem reduct : F1.HasType [] [bottom] (inst client guard) bottom := by
  have z : F1.HasType [] [bottom] (.var 0) bottom := .var rfl kb
  have op : F1.HasType [] [bottom] (.var 0) (.arr U bottom) := .inst z (.arr ku kb)
  exact .app at_bot (.app op (.app at_U ident))

theorem no_omega (wf : ∀ a ∈ g, HasKind d a .star) : ¬ HasType d g program bottom :=
  fun h => not_bottom (result h rfl wf)

theorem no_bottom : ¬ AtBottom program := by
  rintro ⟨n,h⟩
  apply no_omega _ (F1.Embedding.hasType_embed h)
  intro a mem
  exact (List.mem_replicate.mp mem).2 ▸ F1.Embedding.hasKind_embed kb

/-- The precise conjecture in #139, refuted on an F₁-typable subject. -/
theorem refutation : ¬ (∀ m, F1.Typable m → ReachesFree m → AtBottom m) :=
  fun all => no_bottom (all program typable free)

/-- This very root, with no trailing arguments, meets the earlier
necessary conditions. No smaller counterexample extraction is needed. -/
theorem failure : Failure client guard [] := by
  refine ⟨typable,free,no_bottom,⟨1,reduct⟩,by decide,⟨guardBody,.refl _⟩,?_,?_⟩
  · intro n h
    have bad := UniformArrowOperand.no_calls (F1.Embedding.hasType_embed h) (by
      intro a mem
      exact (List.mem_replicate.mp mem).2 ▸ F1.Embedding.hasKind_embed kb) (.refl guard)
    cases bad
  · intro w step
    cases h : freeHead 0 w with
    | false => rfl
    | true => exact (no_bottom (FreeHeadStep.one_step step typable h)).elim

/-- A bare request for the old arrow would suffice to type the first
call on I. A bottom test at the same declaration is then impossible. -/
theorem incompatible (h : F1.HasType [] g guard p)
    (wf : SubjectPreservation.WellFormed [] g) (old : Serves p (.arr U U)) :
    ¬ BottomCalls.Test p := by
  intro test
  have rule := shared (F1.Embedding.hasType_embed h) rfl
    (fun _ mem => F1.Embedding.hasKind_embed (wf _ mem))
  have first := F1.HasType.app old (ident (g := [p]))
  exact not_bottom (rule.result (F1.Embedding.hasType_embed first) rfl
    (F1.Embedding.hasType_embed test) rfl)

/-- Closing z still witnesses loss of a specific type on expansion. -/
theorem closed :
    F1.HasType [] [] (.lam program) (.arr bottom U) ∧
    F1.HasType [] [] (.lam (inst client guard)) (.arr bottom bottom) ∧
    (∀ d g a, (∀ x ∈ g, HasKind d x .star) → ¬ HasType d g (.lam program) (.arr a bottom)) :=
  ⟨.lam kb positive,.lam kb reduct,fun _ _ _ wf h => not_bottom (closed_result h wf)⟩

end FrontierResearch.Lowering.BottomCounterexample
