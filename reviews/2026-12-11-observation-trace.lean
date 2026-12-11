import FrontierResearch.Lowering.ObservedInputs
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


def probes : NeutralSlotLowering.Table 2 :=
  ⟨ObservationSlots.twoInputs,ObservationSlots.twoInputs_omega_kind,
    ObservationSlots.twoInputs_normal,ObservationSlots.twoInputs_pairwise⟩

private theorem accept_normal (pre : List Kind) (h : HasKind d t k)
    (norm : ConversionKeys.isNormal t = true)
    (scan : (match ObservationSlots.decode probes.value pre.length t with
      | none => false
      | some a => decide (Representability.inferKind (pre ++ [.star,.star]) a = some k ∧
        a.subst (ObservationSlots.sub probes.value pre.length) = t)) = true) :
    SlotRecognition.accepts (NeutralSlotLowering.reader probes []) pre h = true := by
  unfold SlotRecognition.accepts
  rw [LocalKinding.key_of_normal h ((ConversionKeys.isNormal_iff _).mp norm) .refl]
  exact scan

theorem producer_accepted :
    SlotRecognition.traceOK (NeutralSlotLowering.reader probes []) [] producer = true := by
  simp only [producer,SlotRecognition.traceOK,SlotRecognition.scan,Bool.and_eq_true,and_true,true_and]
  repeat' apply And.intro
  all_goals first | rfl | exact accept_normal _ _ (by decide) (by decide)

private theorem inferred_table : ObservedInputs.table producer = ⟨2,probes⟩ := by
  simp (disch := decide) only [ObservedInputs.table,producer,ObservedInputs.gather,ObservedInputs.at_normal]
  change Sigma.mk 2 _ = Sigma.mk 2 probes
  apply congrArg (Sigma.mk 2)
  congr 1
  funext i
  match i with
  | ⟨0,_⟩ => rfl
  | ⟨1,_⟩ => rfl
  | ⟨j+2,h⟩ => change j+2 < 2 at h; omega

theorem discovered_and_accepted : (ObservedInputs.table producer).1 = 2 ∧ ObservedInputs.accepts producer = true := by
  unfold ObservedInputs.accepts
  rw [inferred_table]
  exact ⟨rfl,producer_accepted⟩

#guard (ObservedInputs.table producer).1 == 2
#guard ObservedInputs.accepts producer
#guard SlotRecognition.traceOK (NeutralSlotLowering.reader probes []) [] producer

/-- The complete program uses the same declaration twice. The original
requests are incomparable even as unrestricted Fω lookups. -/
theorem whole_program :
    let target := Ty.arr (.arr (request false) (.arr (request true) U)) U
    let program := Term.app (.lam IdentityClientTraces.twoUseBody) supplier
    ∃ p, F1.HasType [] [] supplier p ∧ HasType [] [p] (.var 0) scheme ∧
      F1.HasType [] [p] (.var 0) (request false) ∧ F1.HasType [] [p] (.var 0) (request true) ∧
      HasType [] [] program target ∧ F1.HasType [] [] program target ∧
      (¬ HasType [] [request false] (.var 0) (request true)) ∧
      ¬ HasType [] [request true] (.var 0) (request false) := by
  obtain ⟨p,typed,back,calls⟩ := ObservedInputs.uniform (tail := []) trivial producer discovered_and_accepted.2
  obtain ⟨tr,cover⟩ := IdentityClientTraces.two_uses (LocalKinding.proper sourceTyping)
    (requestKind false) (requestKind true) (kU (d := [])) (sourceCall false) (sourceCall true)
  have joint := UniformClients.whole typed back tr cover trivial
  exact ⟨p,typed,back,calls trivial (requestKind false) (sourceCall false),
    calls trivial (requestKind true) (sourceCall true),joint.2.1,joint.2.2,incomparable⟩

private theorem liveKind : HasKind [unary,high] (.app (.var 1) (.var 0)) .star :=
  .app (.var (i := 1) rfl) (.var rfl)

theorem live_input_rejected :
    SlotRecognition.accepts (NeutralSlotLowering.reader probes []) [unary] liveKind = false := by
  unfold SlotRecognition.accepts
  rw [LocalKinding.key_of_normal liveKind (.app .var .var (fun _ _ h => by cases h)) .refl]
  decide

/-- If two positions store the same input, distinct variables collapse.
This is precisely the ambiguity removed by canonicalization. -/
theorem duplicate_breaks_reflection :
    let xs := fun _ : Fin 2 => I
    let p := Ty.var 0
    let q := Ty.var 1
    F1.HasKind [.star,.star] p .star ∧ F1.HasKind [.star,.star] q .star ∧
      Conv (p.subst (ObservationSlots.sub xs 0)) (q.subst (ObservationSlots.sub xs 0)) ∧ ¬ Conv p q := by
  exact ⟨.var rfl,.var (i := 1) rfl,.refl,
    fun h => (by decide : Ty.var 0 ≠ .var 1) (ObserverPairs.same_normal .var .var h)⟩

theorem empty_table_skips_one_head :
    let xs : Fin 0 → Ty := Fin.elim0
    ObservationSlots.sub xs 1 0 = .var 0 ∧ ObservationSlots.sub xs 1 1 = .var 2 ∧
      ObservationSlots.decode xs 1 (.var 2) = some (.var 1) ∧
      ObservationSlots.decode xs 1 (.var 1) = none := by decide

/-- A free term variable can also receive a new checked declaration. -/
theorem open_assumption : F1.Typable (.var 0) := by
  let t := Ty.app (.var 0) I
  have hk : HasKind [high] t .star := .app (.var rfl) (kInput false)
  let trace : Trace [high] [t] (.var 0) t := .var rfl hk
  have wf : ∀ x ∈ [t], HasKind [high] x .star := fun _ mem => List.mem_singleton.mp mem ▸ hk
  apply NeutralSlotLowering.checked_open (pre := []) (tail := []) probes
    (show F1.FirstContext [.star,.star] from ⟨inferInstance,inferInstance,trivial⟩) trace rfl wf
  intro x mem
  obtain rfl := List.mem_singleton.mp mem
  exact accept_normal [] _ (by decide) (by decide)

#guard !(SlotRecognition.accepts (NeutralSlotLowering.reader probes []) [unary] liveKind)

private abbrev opaqueHigh := Ty.abs .star (.all high (.var 1))
private theorem opaqueKind : HasKind [] opaqueHigh unary := .abs (.all (.var (i := 1) rfl))
private def opaqueTable : NeutralSlotLowering.Table 1 :=
  ⟨fun _ => opaqueHigh,fun _ => opaqueKind,
    fun _ => (ConversionKeys.isNormal_iff _).mp (by decide),
    fun {i j} ne => (ne (Subsingleton.elim i j)).elim⟩

/-- The source can hide genuine high quantification inside a closed input.
Only the complete proper observation receives a first-order slot. -/
theorem opaque_argument : ¬ F1.HasKind [] opaqueHigh unary ∧
    SlotRecognition.accepts (NeutralSlotLowering.reader opaqueTable []) []
      (HasKind.app (HasKind.var (d := [high]) (i := 0) rfl)
        (ProducersSyntax.omega_closed opaqueKind)) = true := by
  constructor
  · intro h
    exact (by decide : Representability.inferKind [] opaqueHigh ≠ some unary)
      (Representability.infer_iff.mpr h)
  · unfold SlotRecognition.accepts
    rw [LocalKinding.key_of_normal _ ((ConversionKeys.isNormal_iff _).mp (by decide)) .refl]
    decide


end FrontierResearch.Lowering.SlotTraceAudit
