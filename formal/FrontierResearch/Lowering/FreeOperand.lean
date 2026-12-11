import FrontierResearch.Lowering.FreeArgumentDemands
import FrontierResearch.Lowering.LookupHeads

/-! Apply any typable operator to any typable operand with a free variable at
its head. Each may come from its own typing. -/
namespace FrontierResearch.Lowering.FreeOperand
open Problem5 Problem5.Omega SingleRedex CriticalDemands
open ConversionCore ConversionNormal FiniteClients

private abbrev bot := FreeHeadLowering.bottom
private abbrev arrow := Ty.arr bot bot
private theorem arrow_kind : F1.HasKind [] arrow .star := .arr (.all (.var rfl)) (.all (.var rfl))

private def choices (ks : List Kind) := ks.map (fun k => LookupHeads.firstConstant k arrow)

private theorem terminal (n : Ty) (normal : BetaNormal n) (kind : F1.HasKind ks n .star)
    (first : ∀ k ∈ ks, F1.FirstKind k) (stop : ∀ k b, n ≠ .all k b)
    (h : F1.HasType [] g m (n.subst (prefixSub (choices ks)))) :
    ∃ a b, F1.HasType [] g m (.arr a b) := by
  rcases LookupHeads.normal_proper_cases normal kind with ⟨k,b,eq⟩ | ⟨a,b,rfl⟩ | ⟨i,k,sp⟩
  · exact (stop k b eq).elim
  · exact ⟨_,_,h⟩
  · have slot := sp.lookup
    obtain ⟨bound, atSlot⟩ := List.getElem?_eq_some_iff.mp slot
    have head := (prefixSub_map_get (fun j => LookupHeads.firstConstant j arrow) ks ⟨i,bound⟩).trans
      (congrArg (fun j => LookupHeads.firstConstant j arrow) atSlot)
    have conv := sp.sub_constant_proper _ head arrow_kind (first _ (List.mem_of_getElem? slot))
    exact ⟨_,_,.conv h (ConversionReflection.reflect_conv (F1.Boundary.typing_is_proper h) arrow_kind conv) arrow_kind⟩

private theorem consume (n : Ty) (ks : List Kind) (normal : BetaNormal n)
    (kind : F1.HasKind ks n .star) (first : ∀ k ∈ ks, F1.FirstKind k)
    (h : F1.HasType [] g m (n.subst (prefixSub (choices ks)))) :
    ∃ a b, F1.HasType [] g m (.arr a b) := by
  induction n generalizing ks with
  | all k b ih =>
    cases kind with
    | all kb =>
      have chosen := LookupHeads.firstConstant_kind (d := []) arrow_kind (k := k) inferInstance
      have opened : F1.HasType [] g m (b.subst (prefixSub (choices (k :: ks)))) := by
        change F1.HasType [] g m (b.subst (prefixSub (LookupHeads.firstConstant k arrow :: choices ks)))
        rw [← instantiate_prefix]
        exact .inst h chosen
      apply ih (k :: ks) (by cases normal; assumption) kb _ opened
      intro j mem
      rcases List.mem_cons.mp mem with rfl | mem
      · infer_instance
      · exact first j mem
  | _ => exact terminal _ normal kind first (by intro k b eq; cases eq) h

/-- Every F₁ typing in the empty kind context has an arrow instance at
the same subject and term context. This includes constructor-headed
normal bodies under arbitrarily many first-order type quantifiers. -/
theorem at_arrow (h : F1.HasType [] g m t) : ∃ a b, F1.HasType [] g m (.arr a b) := by
  have kind := F1.Boundary.typing_is_proper h
  have conv := ConversionReflection.key_in_f1 kind
  have hn := (ConversionKeys.key (F1.Embedding.hasKind_embed kind)).property.1
  apply consume _ [] hn (F1.conv_wellKinded conv).2 (by simp)
  simpa only [choices, List.map_nil, prefixSub, tyIdentity] using F1.HasType.conv h conv (F1.conv_wellKinded conv).2

/-- A free-headed application is exactly a variable applied to a list of arguments. -/
private theorem spine (v : Term) (free : FreeHeadLowering.freeHead 0 v = true) :
    ∃ i ws, v = Splice.apps (.var i) ws := by
  induction v with
  | var i => exact ⟨i, [], rfl⟩
  | lam => cases free
  | app f u ih _ =>
    obtain ⟨i,ws,eq⟩ := ih free
    exact ⟨i,ws ++ [u],by simp [Splice.apps,List.foldl_append,eq]⟩

/-- Some uniform free context types v at ∀X.X. The size of that context is
existential so different terms can start with different sets of free names. -/
def AtBottom (v : Term) : Prop := ∃ n, F1.HasType [] (context n) v bot

private theorem env_wf (n : Nat) : SubjectPreservation.WellFormed [] (context n) :=
  fun _ h => (List.mem_replicate.mp h).2 ▸ F1.HasKind.all (.var rfl)

/-- Extend a uniform free context while keeping every old index and its exact type. -/
theorem grow (h : F1.HasType [] (context n) v t) (le : n ≤ n') :
    F1.HasType [] (context n') v t := by
  have same := SubjectPreservation.typing_rename h id (g' := context n') (by
    intro i a look
    have atOld := (List.getElem?_eq_some_iff.mp look).1
    have slot : i < n := by simpa [context] using atOld
    have val := (List.mem_replicate.mp (List.mem_of_getElem? look)).2
    simp [context, val, Nat.lt_of_lt_of_le slot le])
  simpa only [Subject.rename_id] using same

theorem free_at_bottom (free : FreeHeadLowering.freeHead 0 v = true) (hv : F1.Typable v) :
    AtBottom v := by
  obtain ⟨i,ws,rfl⟩ := spine v free
  exact ⟨_, CriticalHead.free_spine_at_bottom hv (Nat.le_refl _)⟩

/-- Any term with a bottom typing can be supplied to any independently
typable operator. The operator may expose its input through type computation. -/
theorem apply_at_bottom (hv : AtBottom v) (hf : F1.Typable f) : F1.Typable (.app f v) := by
  obtain ⟨n, arg⟩ := hv
  let N := max n (freeWidth f)
  obtain ⟨_, h⟩ := CriticalHead.common_context (n := N) hf (Nat.le_max_right ..)
  obtain ⟨a,b,op⟩ := at_arrow h
  have ka : F1.HasKind [] a .star := by cases F1.Boundary.typing_is_proper op; assumption
  exact ⟨[],context N,b,trivial,env_wf N,.app op (.inst (grow arg (Nat.le_max_left ..)) ka)⟩

/-- If the operand has a free head, typability of an application is
equivalent to separate typability of both children. Shared free names
and arbitrarily complex operator, argument spines and types are allowed. -/
theorem app_iff (free : FreeHeadLowering.freeHead 0 v = true) :
    F1.Typable (.app f v) ↔ F1.Typable f ∧ F1.Typable v :=
  ⟨fun h => ⟨FixedResultReduction.function_typable h, FixedResultReduction.argument_typable h⟩,
   fun ⟨hf,hv⟩ => apply_at_bottom (free_at_bottom free hv) hf⟩

/-- Once-used contractions can hide a usable bottom argument arbitrarily deeply. -/
theorem linear (steps : LinearExpansion.LinearSteps v w) (h : AtBottom w) : AtBottom v := by
  obtain ⟨n, typed⟩ := h
  exact ⟨n, PolymorphicExpansion.reverse_steps steps typed (env_wf n)⟩

/-- A duplicating head can also hide a bottom argument. All but one use must
be direct arguments to free heads. The operand may be open or erased. -/
theorem expand (bound : FreeArgumentDemands.count 0 b ≤ 1) (hu : F1.Typable u)
    (red : AtBottom (Splice.apps (Subject.inst b u) vs)) :
    AtBottom (Splice.apps (.app (.lam b) u) vs) := by
  obtain ⟨n, typed⟩ := red
  let N := max n (freeWidth u)
  obtain ⟨_, arg⟩ := CriticalHead.common_context (n := N) hu (Nat.le_max_right ..)
  exact ⟨N, FreeArgumentDemands.restore trivial bound arg (grow typed (Nat.le_max_left ..))⟩

/-- A bottom-typed head operand can meet every request in a marked
contractum. Exact re-expansion permits arbitrary duplication and trailing calls. -/
theorem restore_bottom (first : F1.FirstContext d) (hu : F1.HasType [] (context n) u bot)
    (red : F1.HasType d (context n) (Splice.apps (Subject.inst b u) vs) t) :
    F1.HasType d (context n) (Splice.apps (.app (.lam b) u) vs) t := by
  obtain ⟨xs, _, each, replay⟩ := head_requests first red
  apply replay hu
  intro a mem
  have ka := F1.Boundary.typing_is_proper (each a mem)
  exact .inst (.var (a := bot) rfl (.all (.var rfl))) ka

/-- Both the operand and the reduct can bring their own bottom typings.
Unlike a bound on uses, this condition also handles two or more local demands. -/
theorem expand_bottom (arg : AtBottom u) (red : AtBottom (Splice.apps (Subject.inst b u) vs)) :
    AtBottom (Splice.apps (.app (.lam b) u) vs) := by
  obtain ⟨n,hu⟩ := arg
  obtain ⟨j,hr⟩ := red
  exact ⟨max n j, restore_bottom trivial (grow hu (Nat.le_max_left ..)) (grow hr (Nat.le_max_right ..))⟩

/-- The operand supplied to the head binder of a critical call cannot
have a bottom typing, even when other arguments follow the redex. -/
theorem critical_head_no_bottom
    (c : CriticalHead.Critical (Splice.apps (.app (.lam b) u) vs)) : ¬ AtBottom u := by
  rintro ⟨n,hu⟩
  let red := Splice.apps (Subject.inst b u) vs
  let N := max n (freeWidth red)
  have good : F1.Typable red := c.smaller _ (.step (CriticalHead.beta_spine (.beta b u) vs))
  obtain ⟨t,typed⟩ := CriticalHead.common_context (n := N) good (Nat.le_max_right ..)
  exact c.fails ⟨[],context N,t,trivial,env_wf N,restore_bottom trivial (grow hu (Nat.le_max_left ..)) typed⟩

/-- Reaching a lambda rules out a bottom typing. -/
theorem no_lambda (h : AtBottom v) (steps : Subject.Steps v (.lam b)) : False := by
  obtain ⟨n, typed⟩ := h
  exact FreeHeadLowering.lambda_not_bottom (F1.Embedding.hasType_embed
    (SubjectPreservation.typing_steps typed (env_wf n) steps))

/-- The operator may be followed by any finite number of typable free-headed
arguments. The number of original lambdas plays no role. -/
theorem spine_iff {vs : List Term} (free : ∀ v ∈ vs, FreeHeadLowering.freeHead 0 v = true) :
    F1.Typable (Splice.apps f vs) ↔ F1.Typable f ∧ ∀ v ∈ vs, F1.Typable v := by
  induction vs generalizing f with
  | nil => simp [Splice.apps]
  | cons v vs ih =>
    change F1.Typable (Splice.apps (.app f v) vs) ↔ _
    rw [ih (fun w hw => free w (.tail _ hw)), app_iff (free v (by simp))]
    simp only [List.mem_cons, forall_eq_or_imp]
    exact and_assoc

/-- A critical application rejects every operand that can take bottom. -/
theorem critical_no_bottom (bad : CriticalHead.Critical (.app f v)) : ¬ AtBottom v :=
  fun h => bad.fails (apply_at_bottom h (bad.smaller _ .function))

/-- The last operand of a critical application cannot be free-headed. -/
theorem critical (bad : CriticalHead.Critical (.app f v)) : FreeHeadLowering.freeHead 0 v = false := by
  cases eq : FreeHeadLowering.freeHead 0 v with
  | false => rfl
  | true => exact (bad.fails ((app_iff eq).mpr ⟨bad.smaller _ .function, bad.smaller _ .argument⟩)).elim

/-- The same exclusion holds for constructor-minimal counterexamples to collapse. -/
theorem minimal (bad : SmallestWitness.MinimalBad (.app f v)) : FreeHeadLowering.freeHead 0 v = false := by
  cases eq : FreeHeadLowering.freeHead 0 v with
  | false => rfl
  | true =>
    have smaller {m : Term} (src : Omega.Typable m)
        (lt : LinearNormal.constructors m < LinearNormal.constructors (.app f v)) : F1.Typable m := by
      apply Classical.byContradiction
      intro no
      exact (Nat.not_le_of_gt lt) (bad.2 m ⟨src, no⟩)
    have funOk := smaller (SmallestWitness.omega_child_typable bad.1.1 (.left .here))
      (by simp only [LinearNormal.constructors]; omega)
    have argOk := smaller (SmallestWitness.omega_child_typable bad.1.1 (.right .here))
      (by simp only [LinearNormal.constructors]; omega)
    exact (bad.1.2 ((app_iff eq).mpr ⟨funOk,argOk⟩)).elim

end FrontierResearch.Lowering.FreeOperand
