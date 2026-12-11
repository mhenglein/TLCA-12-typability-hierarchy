import FrontierResearch.Lowering.SlotRecognition
import FrontierResearch.Lowering.UnaryBinderBoundary

/-! A producer with a locally quantified G and two actual uses of the same
polymorphic p. The two outer clients instantiate H differently. -/
namespace FrontierResearch.Lowering.SlotTraceAudit
open Problem5 Problem5.Omega OmegaTrace
abbrev U := Rigid.unitTy
abbrev unary := Rigid.unary
abbrev high := Rigid.high
abbrev I := UnaryBinderBoundary.input false
abbrev D := UnaryBinderBoundary.input true
abbrev endo (a : Ty) := Ty.arr a a
abbrev kont (a b : Ty) := Ty.arr (endo a) (.arr (endo b) U)
abbrev result (a b : Ty) := Ty.arr U (.arr (kont a b) U)
abbrev useAt (f : Ty) := Ty.app (.var 0) (.app (.var 1) f)
abbrev L := useAt I
abbrev R := useAt D
abbrev sourceBody := Ty.all unary (result L R)
abbrev scheme := Ty.all high sourceBody
abbrev supplier := Term.lam IdentityClientTraces.twoUseBody

private theorem kU : F1.HasKind d U .star := .all (.arr (.var rfl) (.var rfl))
private theorem kInput (f : Bool) : HasKind d (UnaryBinderBoundary.input f) unary :=
  ProducersSyntax.omega_closed (F1.Embedding.hasKind_embed (UnaryBinderBoundary.input_kind f))
private theorem kUse (f : Bool) : HasKind [unary,high] (useAt (UnaryBinderBoundary.input f)) .star :=
  .app (.var rfl) (.app (.var (i := 1) rfl) (kInput f))
private theorem kKont (ka : HasKind d a .star) (kb : HasKind d b .star) :
    HasKind d (kont a b) .star :=
  .arr (.arr ka ka) (.arr (.arr kb kb) (F1.Embedding.hasKind_embed kU))

def producer : Trace [high] [] supplier sourceBody :=
  let ku : HasKind [unary,high] U .star := F1.Embedding.hasKind_embed kU
  let kc := kKont (kUse false) (kUse true)
  let p : Trace [unary,high] [kont L R,U] (.var 1) U := .var (i := 1) rfl ku
  let k : Trace [unary,high] [kont L R,U] (.var 0) (kont L R) := .var rfl kc
  .gen (.lam ku (.lam kc (.app (.app k (.inst p (kUse false))) (.inst p (kUse true)))))

private theorem sourceTyping : HasType [] [] supplier scheme := .gen producer.typing

abbrev observer (separate : Bool) : Ty :=
  if separate then .abs unary (.app (.var 0) U) else .abs unary U

abbrev request (separate : Bool) := result U (if separate then endo U else U)

private theorem requestKind (s : Bool) : F1.HasKind [] (request s) .star := by
  cases s <;> apply Representability.infer_iff.mp <;> decide

private theorem sourceCall (s : Bool) : HasType [] [scheme] (.var 0) (request s) := by
  have kh : HasKind [] (observer s) high := by
    cases s
    · exact .abs (F1.Embedding.hasKind_embed kU)
    · exact .abs (.app (.var rfl) (F1.Embedding.hasKind_embed kU))
  have start : HasType [] [scheme] (.var 0) scheme := .var rfl (LocalKinding.proper sourceTyping)
  let opened := HasType.inst start kh
  have q : HasType [] [scheme] (.var 0)
      (instantiate ((result L R).subst (liftSub (FiniteClients.oneSub (observer s)))) I) := by
    exact .inst opened (kInput false)
  exact .conv q (by cases s <;> exact ConversionKeys.passes_conv 5 _) (F1.Embedding.hasKind_embed (requestKind s))

private theorem incomparable :
    (¬ HasType [] [request false] (.var 0) (request true)) ∧
     ¬ HasType [] [request true] (.var 0) (request false) := by
  have ne : ¬ Conv (request false) (request true) := by
    intro cv
    exact (by decide : request false ≠ request true)
      (ObserverPairs.same_normal ((ConversionKeys.isNormal_iff _).mp (by decide))
        ((ConversionKeys.isNormal_iff _).mp (by decide)) cv)
  exact ⟨fun h => ne (SharedLookupExamples.arrow_lookup h),
    fun h => ne (SharedLookupExamples.arrow_lookup h).sym⟩

end FrontierResearch.Lowering.SlotTraceAudit
