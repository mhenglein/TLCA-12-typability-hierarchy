import FrontierResearch.Lowering.BottomCalls

/-! An actual typing at the universal arrow suffices for exact reverse
head reduction. The operand need never reduce to a lambda. -/
namespace FrontierResearch.Lowering.UniversalRequests
open Problem5 Problem5.Omega Subject CriticalDemands UniformArrowOperand
open ConversionNormal ConversionCore FiniteClients FreeHeadLowering

private theorem kb : F1.HasKind d bottom .star := .all (.var rfl)
private theorem ks : F1.HasKind d scheme .star :=
  .all (.all (.arr (.var rfl) (.var rfl)))

private def choices (qs : List Kind) := qs.map (fun k => LookupHeads.firstConstant k bottom)

private theorem stop (n : Ty) (hn : BetaNormal n) (kn : F1.HasKind qs n .star)
    (first : ∀ k ∈ qs, F1.FirstKind k) (last : ∀ k b, n ≠ .all k b) :
    F1.HasType qs [scheme] (.var 0) n ∨
    ∀ {g u}, F1.HasType [] g u (n.subst (prefixSub (choices qs))) → F1.HasType [] g u bottom := by
  rcases LookupHeads.normal_proper_cases hn kn with ⟨k,b,eq⟩ | ⟨a,b,rfl⟩ | ⟨i,k,sp⟩
  · exact (last k b eq).elim
  · cases kn with
    | arr l r => exact .inl (specialize (.var rfl ks) l r)
  · right
    intro g u src
    have slot := sp.lookup
    obtain ⟨bound,atSlot⟩ := List.getElem?_eq_some_iff.mp slot
    have head := (prefixSub_map_get (fun j => LookupHeads.firstConstant j bottom) qs ⟨i,bound⟩).trans
      (congrArg (fun j => LookupHeads.firstConstant j bottom) atSlot)
    have cv := sp.sub_constant_proper _ head kb (first _ (List.mem_of_getElem? slot))
    exact .conv src (ConversionReflection.reflect_conv (F1.Boundary.typing_is_proper src) kb cv) kb

/-- Keep the open body for the arrow case. In the other case, the
substitution being accumulated sends every slot to constant bottom. -/
private theorem normal (n : Ty) (hn : BetaNormal n) (kn : F1.HasKind qs n .star)
    (first : ∀ k ∈ qs, F1.FirstKind k) :
    F1.HasType qs [scheme] (.var 0) n ∨
    ∀ {g u}, F1.HasType [] g u (n.subst (prefixSub (choices qs))) → F1.HasType [] g u bottom := by
  induction n generalizing qs with
  | all k b ih =>
    cases kn with
    | all body =>
      have fk : ∀ j ∈ k :: qs, F1.FirstKind j := by
        intro j mem
        rcases List.mem_cons.mp mem with rfl | mem
        · infer_instance
        · exact first j mem
      rcases ih (by cases hn; assumption) body fk with lookup | give
      · exact .inl (.gen lookup)
      · right
        intro g u src
        apply give
        change F1.HasType [] g u
          (b.subst (prefixSub (LookupHeads.firstConstant k bottom :: choices qs)))
        rw [← instantiate_prefix]
        exact .inst src (LookupHeads.firstConstant_kind kb inferInstance)
  | _ => exact stop _ hn kn first (by intro k b h; cases h)

/-- Every closed proper request is supplied by the universal arrow
or can itself supply bottom. -/
theorem classify (kt : F1.HasKind [] t .star) : Serves scheme t ∨ Serves t bottom := by
  have cv := ConversionReflection.key_in_f1 kt
  have hn := (ConversionKeys.key (F1.Embedding.hasKind_embed kt)).property.1
  rcases normal _ hn (F1.conv_wellKinded cv).2 (by simp) with read | give
  · exact .inl (.conv read cv.sym kt)
  · right
    apply give
    simpa only [choices,List.map_nil,prefixSub,tyIdentity] using
      (F1.HasType.conv (.var (g := [t]) (i := 0) rfl kt) cv (F1.conv_wellKinded cv).2)

/-- Any supplier without a bottom typing can only receive requests
that the universal arrow serves. The supplier need not have that arrow. -/
theorem covered (h : F1.HasType [] g u t) (lack : ¬ F1.HasType [] g u bottom) :
    Serves scheme t := by
  rcases classify (F1.Boundary.typing_is_proper h) with read | give
  · exact read
  · exact (lack (CallCompatibleIdentity.use_at give h)).elim

/-- One declaration works simultaneously for every possible use, even
across different derivations of the contractum. -/
theorem principal (h : F1.HasType [] g u scheme) :
    ∃ p, F1.HasType [] g u p ∧ ∀ t, F1.HasType [] g u t → Serves p t := by
  by_cases bot : F1.HasType [] g u bottom
  · exact ⟨bottom,bot,fun _ req => .inst (.var rfl kb) (F1.Boundary.typing_is_proper req)⟩
  · exact ⟨scheme,h,fun _ req => covered req bot⟩

theorem restore (first : F1.FirstContext d) (hu : F1.HasType [] (context n) u scheme)
    (red : F1.HasType d (context n) (Splice.apps (inst b u) vs) t) :
    F1.HasType d (context n) (Splice.apps (.app (.lam b) u) vs) t := by
  obtain ⟨_,arg,use⟩ := principal hu
  obtain ⟨_,_,each,replay⟩ := head_requests first red
  exact replay arg (fun t mem => use t (each t mem))

/-- This excludes every head operand with the scheme, irrespective of
whether its head normal form starts with a lambda or a free variable. -/
theorem critical (bad : CriticalHead.Critical (Splice.apps (.app (.lam b) u) vs)) :
    ¬ F1.HasType [] (context n) u scheme := by
  intro hu
  let red := Splice.apps (inst b u) vs
  let N := max n (SingleRedex.freeWidth red)
  have good : F1.Typable red := bad.smaller _ (.step (CriticalHead.beta_spine (.beta b u) vs))
  obtain ⟨t,head⟩ := CriticalHead.common_context (n := N) good (Nat.le_max_right ..)
  have wf : SubjectPreservation.WellFormed [] (context N) :=
    fun _ mem => (List.mem_replicate.mp mem).2 ▸ kb
  exact bad.fails ⟨[],context N,t,trivial,wf,
    restore trivial (FreeOperand.grow hu (Nat.le_max_left ..)) head⟩

end FrontierResearch.Lowering.UniversalRequests
