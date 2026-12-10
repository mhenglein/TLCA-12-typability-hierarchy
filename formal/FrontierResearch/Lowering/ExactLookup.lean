import FrontierResearch.Lowering.ComputedInstances
import FrontierResearch.Lowering.FreeHeadLowering
import FrontierResearch.Lowering.Representability
import FrontierResearch.Lowering.LookupNormalForm
import FrontierResearch.Lowering.LookupHeads

/-! Exact variable lookup with a first-order declaration. The proof follows
the leading quantifiers of the declaration, with freedom to reselect any
of the constructor arguments already supplied. -/
namespace FrontierResearch.Lowering.ExactLookup

open Problem5 Problem5.Omega OmegaTrace LocalReduction
open ConversionCore ConversionNormal ConversionKeys LocalKinding LocalSubstitution
open FiniteClients (prefixSub instantiate_prefix prefixSub_map_get)

abbrev Ordinary (d : List Kind) (g : List Ty) (m : Term) (a : Ty) : Prop :=
  ∃ h : Trace d g m a, firstOnly h = true

/-- Constructor arguments for the already-consumed prefix, youngest first. -/
private inductive Arguments (d : List Kind) : List Kind → List Ty → Prop where
  | nil : Arguments d [] []
  | cons : HasKind d a k → Arguments d ks xs → Arguments d (k :: ks) (a :: xs)

private theorem Arguments.length_eq (args : Arguments d ks xs) : xs.length = ks.length := by
  induction args with
  | nil => rfl
  | cons _ _ ih => simp [ih]

private theorem Arguments.valid (args : Arguments d ks xs) :
    Valid (ks ++ d) d (prefixSub xs) := by
  induction args with
  | nil => exact fun h => .var h
  | cons hk _ ih =>
    intro i k look
    cases i with
    | zero => cases Option.some.inj look; exact hk
    | succ i => exact ih look

private theorem prefix_tail (xs : List Ty) (i : Nat) :
    prefixSub xs (xs.length + i) = .var i := by
  induction xs with
  | nil => simp [prefixSub]
  | cons a xs ih => simpa [prefixSub, Nat.succ_add] using ih

/-- The current type still comes from a suffix of the original normalized
declaration. Every earlier argument may be chosen again in the same context. -/
private def PrefixUse (d : List Kind) (g : List Ty) (m : Term) (t : Ty) : Prop :=
  ∃ (ks : List Kind) (b : Ty) (xs : List Ty),
    F1.FirstContext ks ∧ F1.HasKind (ks ++ d) b .star ∧ BetaNormal b ∧ Arguments d ks xs ∧
    Conv (b.subst (prefixSub xs)) t ∧
    ∀ ys, Arguments d ks ys → Ordinary d g m (b.subst (prefixSub ys))

private theorem start {p : Ty} (hp : F1.HasKind d p .star)
    (eq : Conv a p) (base : Ordinary d g m a) : PrefixUse d g m a := by
  let n := key (F1.Embedding.hasKind_embed hp)
  have cv := eq.trans n.property.2
  have kn := (F1.conv_wellKinded (ConversionReflection.key_in_f1 hp)).2
  refine ⟨[], n.val, [], trivial, kn, n.property.1, .nil, ?_, ?_⟩
  · simpa only [prefixSub, tyIdentity] using cv.sym
  · intro ys args
    cases args
    obtain ⟨v, good⟩ := base
    simpa only [prefixSub, tyIdentity] using
      (show Ordinary d g m n.val from ⟨.conv v cv (F1.Embedding.hasKind_embed kn), good⟩)

private theorem finish (p : PrefixUse d g m t) (kt : HasKind d t .star) :
    Ordinary d g m t := by
  obtain ⟨_, _, xs, _, _, _, typed, cv, rebuild⟩ := p
  obtain ⟨v, good⟩ := rebuild xs typed
  exact ⟨.conv v cv kt, good⟩

private theorem from_bottom (base : Ordinary d g m FreeHeadLowering.bottom)
    (kt : HasKind d t .star) : Ordinary d g m t := by
  obtain ⟨h, good⟩ := base
  exact ⟨.inst h kt, Bool.and_eq_true_iff.mpr ⟨good, rfl⟩⟩

/-- An original leading quantifier consumes its actual argument, while the
proof for the remaining suffix retains every alternative choice. -/
private theorem consume_all (kinds : F1.FirstContext ks)
    (kind : F1.HasKind (ks ++ d) (.all k b) .star) (normal : BetaNormal (.all k b))
    (args : Arguments d ks xs) (cv : Conv ((Ty.all k b).subst (prefixSub xs)) (.all q c))
    (rebuild : ∀ ys, Arguments d ks ys → Ordinary d g m ((Ty.all k b).subst (prefixSub ys)))
    (ka : HasKind d a q) : PrefixUse d g m (instantiate c a) := by
  obtain ⟨rfl, bodies⟩ := NormalInversion.all_parts cv
  cases kind with
  | all kb =>
    have nb : BetaNormal b := by cases normal; assumption
    refine ⟨k :: ks, b, a :: xs, ⟨inferInstance, kinds⟩, kb, nb, .cons ka args, ?_, ?_⟩
    · rw [← instantiate_prefix]
      exact Rigid.raw_sub bodies (FiniteClients.oneSub a)
    · intro ys typed
      cases typed with
      | @cons x _ _ tail hx ht =>
        obtain ⟨v, good⟩ := rebuild tail ht
        rw [← instantiate_prefix]
        exact ⟨.inst v hx, Bool.and_eq_true_iff.mpr ⟨good, F1.FirstKind.ok⟩⟩

private def Progress (d : List Kind) (g : List Ty) (m : Term) (t : Ty) : Prop :=
  Ordinary d g m FreeHeadLowering.bottom ∨ PrefixUse d g m t

private theorem Progress.convert (p : Progress d g m u) (cv : Conv u t) : Progress d g m t := by
  rcases p with bot | ⟨ks,b,xs,fk,kb,nb,args,bv,rest⟩
  · exact .inl bot
  · exact .inr ⟨ks,b,xs,fk,kb,nb,args,bv.trans cv,rest⟩

private theorem context_cut (ctx : F1.FirstContext d) : d.map LocalProjection.cut = d := by
  induction d with
  | nil => rfl
  | cons k d ih =>
    letI : F1.FirstKind k := ctx.1
    simp only [List.map_cons, LocalClasses.cut_first, ih ctx.2]

private theorem exact_slot (ctx : F1.FirstContext d)
    (ka : F1.HasKind d a .star) (kt : F1.HasKind d t .star) (slot : g[i]? = some a)
    (ord : Ordinary d [a] (.var 0) t) : F1.HasType d g (.var i) t := by
  obtain ⟨h, good⟩ := ord
  have lowered := LocalTrace.lower h (LocalClasses.covered_accepts h (firstOnly_covered h good))
    (.cons (F1.Embedding.hasKind_embed ka) .nil)
  rw [context_cut ctx, LocalClasses.project_first ka, LocalClasses.project_first kt] at lowered
  have ca := ConversionReflection.key_in_f1 ka
  have ct := ConversionReflection.key_in_f1 kt
  have kn := (F1.conv_wellKinded ca).2
  have old := F1.HasType.conv (F1.HasType.var slot ka) ca kn
  have subst := SubjectPreservation.typing_subst lowered
    (by simpa [SubjectPreservation.WellFormed] using kn) (g' := g) (s := fun _ => .var i)
  have lookup : SubjectPreservation.TypedSub d [(key (F1.Embedding.hasKind_embed ka)).val] g (fun _ => .var i) := by
    intro j b here
    cases j with
    | zero => cases Option.some.inj here; exact old
    | succ j => simp at here
  exact .conv (subst lookup) ct.sym kt

private theorem elim_kind (chain : LookupNormalForm.Elim d a t) (ka : HasKind d a .star) :
    HasKind d t .star := by
  induction chain with
  | base => exact ka
  | inst _ hk ih => exact kind_inst (LocalTrace.unAll ih) hk
  | conv _ _ hk _ => exact hk

private theorem bottom_first : F1.HasKind d FreeHeadLowering.bottom .star := .all (.var rfl)

private def constantArgs (ks : List Kind) : List Ty :=
  ks.map (fun k => LookupHeads.firstConstant k FreeHeadLowering.bottom)

private theorem constants_typed (d : List Kind) (kinds : F1.FirstContext ks) :
    Arguments d ks (constantArgs ks) := by
  induction ks with
  | nil => exact .nil
  | cons k ks ih =>
    exact .cons (F1.Embedding.hasKind_embed (LookupHeads.firstConstant_kind bottom_first kinds.1))
      (ih kinds.2)

private theorem first_at {j : Nat} (ctx : F1.FirstContext ks) (look : ks[j]? = some k) :
    F1.FirstKind k := by
  induction ks generalizing j with
  | nil => simp at look
  | cons q qs ih =>
    cases j with
    | zero => cases Option.some.inj look; exact ctx.1
    | succ i => exact ih ctx.2 look

/-- At a high call the head is either an original leading binder, an arrow,
or a constructor variable. A variable in the consumed prefix can be set to
a constant returning ∀X.X. A variable from the ambient kind context is
rigid and cannot expose a universal quantifier. -/
private theorem advance (p : PrefixUse d g m (.all q c)) (ka : HasKind d a q) :
    Progress d g m (instantiate c a) := by
  obtain ⟨ks, body, xs, first, kind, normal, args, cv, rebuild⟩ := p
  rcases LookupHeads.normal_proper_cases normal kind with ⟨j,b,rfl⟩ | ⟨u,v,rfl⟩ | ⟨i,k,spine⟩
  · exact .inr (consume_all first kind normal args cv rebuild ka)
  · exact (NormalInversion.arrow_not_all cv).elim
  · by_cases localHead : i < ks.length
    · have slot := spine.lookup
      rw [List.getElem?_append_left localHead] at slot
      have hk := first_at first slot
      have index : ks.get ⟨i,localHead⟩ = k := by
        rw [List.getElem?_eq_getElem localHead] at slot
        exact Option.some.inj slot
      have headChoice : prefixSub (constantArgs ks) i =
          LookupHeads.firstConstant k FreeHeadLowering.bottom := by
        exact (prefixSub_map_get _ ks ⟨i,localHead⟩).trans
          (congrArg (fun j => LookupHeads.firstConstant j FreeHeadLowering.bottom) index)
      obtain ⟨value, good⟩ := rebuild _ (constants_typed d first)
      have eq := spine.sub_constant_proper _ headChoice (bottom_first (d := [])) hk
      exact .inl ⟨.conv value eq (F1.Embedding.hasKind_embed bottom_first), good⟩
    · have hlen := args.length_eq
      have atTail := prefix_tail xs (i - xs.length)
      have pos : xs.length + (i - xs.length) = i := by omega
      rw [pos] at atTail
      exact (spine.sub_variable_not_all _ atTail cv).elim


private theorem elim_replay (chain : LookupNormalForm.Elim d a t) (base : Ordinary d g m a)
    (hp : F1.HasKind d p .star) (cv : Conv a p) : Ordinary d g m t := by
  have ready : Progress d g m t := by
    induction chain with
    | base => exact .inr (start hp cv base)
    | inst _ hk ih =>
      rcases ih with bot | rest
      · exact .inl bot
      · exact advance rest hk
    | conv _ eq _ ih => exact ih.convert eq
  obtain ⟨h, _⟩ := base
  have kt := elim_kind chain (proper h.typing)
  exact ready.elim (fun bot => from_bottom bot kt) (fun rest => finish rest kt)

/-- Replay an arbitrary implicit type-rule chain from a first-order representable
declaration. The subject can be any term already supplied at the declaration
with an ordinary proof. The result may still contain higher-order constructors. -/
theorem replay (chain : LookupNormalForm.NormalUse d a t) (base : Ordinary d g m a)
    (hp : F1.HasKind d p .star) (cv : Conv a p) : Ordinary d g m t := by
  induction chain generalizing g p with
  | elim e => exact elim_replay e base hp cv
  | @gen q d b t A inner eq hk ih =>
    obtain ⟨v, ok⟩ := base
    have shifted := LocalReduction.under_kind v ok q
    have kp : F1.HasKind (q :: d) (p.rename Nat.succ) .star :=
      F1.Boundary.kind_rename (r := Nat.succ) hp (fun {_ _} look => look)
    obtain ⟨body, good⟩ := ih shifted kp (convRename cv Nat.succ)
    exact ⟨.conv (.gen body) eq hk, good⟩

theorem variable_ordinary (source : HasType d g (.var i) t) (slot : g[i]? = some a)
    (ka : HasKind d a .star) (ok : Representability.canRepresent ka = true) :
    Ordinary d g (.var i) t := by
  obtain ⟨p, hp, cv⟩ := (Representability.canRepresent_iff ka).mp ok
  exact replay (LookupNormalForm.of_hasType source rfl slot)
    ⟨.var slot ka, rfl⟩ hp cv

/-- A variable retains both its original declaration and its exact result.
No assumption is needed on unused declarations in the same term context. -/
theorem variable_iff (ctx : F1.FirstContext d) (slot : g[i]? = some a)
    (ka : F1.HasKind d a .star) (kt : F1.HasKind d t .star) :
    HasType d g (.var i) t ↔ F1.HasType d g (.var i) t := by
  refine ⟨fun h => ?_, F1.Embedding.hasType_embed⟩
  have use := LookupNormalForm.of_hasType h rfl slot
  have base : Ordinary d [a] (.var 0) a :=
    ⟨.var rfl (F1.Embedding.hasKind_embed ka), rfl⟩
  exact exact_slot ctx ka kt slot (replay use base ka .refl)

end FrontierResearch.Lowering.ExactLookup
