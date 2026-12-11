import FrontierResearch.Lowering.CriticalHead
import FrontierResearch.Lowering.LookupHeads

/-! Apply any typable operator to any typable operand with a free variable at
its head. Each may come from its own typing. -/
namespace FrontierResearch.Lowering.FreeOperand
open Problem5 Problem5.Omega SingleRedex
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

/-- If the operand has a free head, typability of an application is
equivalent to separate typability of both children. Shared free names
and arbitrarily complex operator, argument spines and types are allowed. -/
theorem app_iff (free : FreeHeadLowering.freeHead 0 v = true) :
    F1.Typable (.app f v) ↔ F1.Typable f ∧ F1.Typable v := by
  constructor
  · intro h
    exact ⟨FixedResultReduction.function_typable h, FixedResultReduction.argument_typable h⟩
  · rintro ⟨hf,hv⟩
    let n := max (freeWidth f) (freeWidth v)
    obtain ⟨_, h⟩ := CriticalHead.common_context (n := n) hf (Nat.le_max_left ..)
    obtain ⟨a,b,op⟩ := at_arrow h
    have ka : F1.HasKind [] a .star := by cases F1.Boundary.typing_is_proper op; assumption
    obtain ⟨i, ws, eq⟩ := spine v free
    subst v
    have arg := CriticalHead.free_spine_at_bottom hv (n := n) (Nat.le_max_right ..)
    exact ⟨[],_,b,trivial,fun _ mem => (List.mem_replicate.mp mem).2 ▸ F1.HasKind.all (.var rfl),
      .app op (.inst arg ka)⟩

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

/-- The last operand of a critical application cannot be free-headed. -/
theorem critical (bad : CriticalHead.Critical (.app f v)) : FreeHeadLowering.freeHead 0 v = false := by
  cases eq : FreeHeadLowering.freeHead 0 v with
  | false => rfl
  | true => exact (bad.fails ((app_iff eq).mpr ⟨bad.smaller _ .function, bad.smaller _ .argument⟩)).elim

end FrontierResearch.Lowering.FreeOperand
