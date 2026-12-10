import FrontierResearch.Lowering.ComputedInstances
import FrontierResearch.Lowering.FreeHeadLowering
import FrontierResearch.Lowering.Representability
import FrontierResearch.Lowering.VariableSpine
import FrontierResearch.Lowering.LookupNormalForm
import FrontierResearch.Lowering.LookupHeads

/-! Exact replay of implicit type operations.

Normalize the declaration and inspect its leading universal binders. If every
one has order at most one, every lookup can keep the original declaration and
result using only ordinary term-level instantiations. Types below an arrow and
arguments of a variable-headed application spine are unrestricted. -/
namespace FrontierResearch.Lowering.ExactLookup

open Problem5 Problem5.Omega OmegaTrace LocalReduction
open ConversionCore ConversionNormal ConversionKeys LocalKinding LocalSubstitution
open FiniteClients (prefixSub instantiate_prefix prefixSub_map_get)

abbrev Ordinary (d : List Kind) (g : List Ty) (m : Term) (a : Ty) : Prop :=
  ∃ h : Trace d g m a, firstOnly h = true

/-- Inspect only consecutive outer universal binders. Use `prefixOK` on a
well-kinded declaration to normalize constructor redexes before this test. -/
def lowPrefix : Ty → Bool
  | .all k b => F1.firstKind k && lowPrefix b
  | _ => true

def prefixOK (ka : HasKind d a .star) : Bool := lowPrefix (key ka).val

theorem lowPrefix_rename (t : Ty) (r : Nat → Nat) : lowPrefix (t.rename r) = lowPrefix t := by
  induction t generalizing r with
  | all k b ih => simp only [Ty.rename, lowPrefix, ih]
  | _ => rfl

theorem lowPrefix_first (ht : F1.HasKind d t k) : lowPrefix t = true := by
  induction ht with
  | all _ ih => simp only [lowPrefix, F1.FirstKind.ok, ih, Bool.and_self]
  | _ => rfl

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
    HasKind (ks ++ d) b .star ∧ lowPrefix b = true ∧ BetaNormal b ∧ Arguments d ks xs ∧
    Conv (b.subst (prefixSub xs)) t ∧
    ∀ ys, Arguments d ks ys → Ordinary d g m (b.subst (prefixSub ys))

private theorem start (hp : HasKind d p .star) (np : BetaNormal p) (low : lowPrefix p = true)
    (cv : Conv a p) (base : Ordinary d g m a) : PrefixUse d g m a := by
  refine ⟨[], p, [], hp, low, np, .nil, ?_, ?_⟩
  · simpa only [prefixSub, tyIdentity] using cv.sym
  · intro ys args
    cases args
    obtain ⟨v, good⟩ := base
    simpa only [prefixSub, tyIdentity] using
      (show Ordinary d g m p from ⟨.conv v cv hp, good⟩)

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
private theorem consume_all (kind : HasKind (ks ++ d) (.all k b) .star)
    (low : lowPrefix (.all k b) = true) (normal : BetaNormal (.all k b))
    (args : Arguments d ks xs) (cv : Conv ((Ty.all k b).subst (prefixSub xs)) (.all q c))
    (rebuild : ∀ ys, Arguments d ks ys → Ordinary d g m ((Ty.all k b).subst (prefixSub ys)))
    (ka : HasKind d a q) : PrefixUse d g m (instantiate c a) := by
  obtain ⟨rfl, bodies⟩ := NormalInversion.all_parts cv
  obtain ⟨ordinary, tailLow⟩ := Bool.and_eq_true_iff.mp low
  cases kind with
  | all kb =>
    have nb : BetaNormal b := by cases normal; assumption
    refine ⟨k :: ks, b, a :: xs, kb, tailLow, nb, .cons ka args, ?_, ?_⟩
    · rw [← instantiate_prefix]
      exact Rigid.raw_sub bodies (FiniteClients.oneSub a)
    · intro ys typed
      cases typed with
      | @cons x _ _ tail hx ht =>
        obtain ⟨v, good⟩ := rebuild tail ht
        rw [← instantiate_prefix]
        exact ⟨.inst v hx, Bool.and_eq_true_iff.mpr ⟨good, ordinary⟩⟩

private def Progress (d : List Kind) (g : List Ty) (m : Term) (t : Ty) : Prop :=
  Ordinary d g m FreeHeadLowering.bottom ∨ PrefixUse d g m t

private theorem Progress.convert (p : Progress d g m u) (cv : Conv u t) : Progress d g m t := by
  rcases p with bot | ⟨ks,b,xs,fk,kb,nb,args,bv,rest⟩
  · exact .inl bot
  · exact .inr ⟨ks,b,xs,fk,kb,nb,args,bv.trans cv,rest⟩

theorem context_cut (ctx : F1.FirstContext d) : d.map LocalProjection.cut = d := by
  induction d with
  | nil => rfl
  | cons k d ih =>
    letI : F1.FirstKind k := ctx.1
    simp only [List.map_cons, LocalClasses.cut_first, ih ctx.2]

/-- A first-order context is projected by normalizing each declaration. Keep
the original slot alongside its F₁ conversion, to restore all declarations. -/
private theorem first_env (wf : SubjectPreservation.WellFormed d g) :
    ∃ e, LocalTrace.Env d g e ∧ SubjectPreservation.WellFormed d e ∧
      ∀ {i : Nat} {x : Ty}, e[i]? = some x → ∃ y, g[i]? = some y ∧ F1.Conv d .star y x := by
  induction g with
  | nil => exact ⟨[], .nil, by simp [SubjectPreservation.WellFormed], by simp⟩
  | cons a g ih =>
    have ka := wf a (.head _)
    have cv := ConversionReflection.key_in_f1 ka
    obtain ⟨e, env, ew, slots⟩ := ih (fun t ht => wf t (.tail _ ht))
    have step := LocalTrace.Env.cons (F1.Embedding.hasKind_embed ka) env
    rw [LocalClasses.project_first ka] at step
    refine ⟨_,step,?_,?_⟩
    · intro t ht
      rcases List.mem_cons.mp ht with rfl | ht
      · exact (F1.conv_wellKinded cv).2
      · exact ew t ht
    · intro i x look
      cases i with
      | zero => cases Option.some.inj look; exact ⟨_,rfl,cv⟩
      | succ j =>
        obtain ⟨y,orig,eq⟩ := slots look
        exact ⟨y,orig,eq⟩

/-- A first-order external context can keep all its declarations while an
arbitrary proper result is projected into F₁. -/
theorem Ordinary.project_typing (h : Ordinary d g m t) (ctx : F1.FirstContext d)
    (wf : SubjectPreservation.WellFormed d g) (kt : HasKind d t .star) :
    F1.HasType d g m (LocalProjection.project kt) := by
  obtain ⟨v, ok⟩ := h
  obtain ⟨e,env,ew,slots⟩ := first_env wf
  have low := LocalTrace.lower v (LocalClasses.covered_accepts v (firstOnly_covered v ok)) env
  rw [context_cut ctx] at low
  have subs : SubjectPreservation.TypedSub d e g (fun i => Term.var (id i)) := by
    intro i x look
    obtain ⟨y,orig,cv⟩ := slots look
    have ⟨ky,kx⟩ := F1.conv_wellKinded cv
    exact .conv (.var orig ky) cv kx
  have restored := SubjectPreservation.typing_subst low ew subs
  rw [VariableSpine.subst_vars, Subject.rename_id] at restored
  exact restored

/-- Ordinary replay preserves the complete judgment when its external context
and result already belong to F₁. Intermediate proof types remain unrestricted. -/
theorem Ordinary.exact_typing (h : Ordinary d g m t) (ctx : F1.FirstContext d)
    (wf : SubjectPreservation.WellFormed d g) (kt : F1.HasKind d t .star) :
    F1.HasType d g m t := by
  have low := h.project_typing ctx wf (F1.Embedding.hasKind_embed kt)
  rw [LocalClasses.project_first kt] at low
  exact .conv low (ConversionReflection.key_in_f1 kt).sym kt

private theorem exact_slot (ctx : F1.FirstContext d)
    (ka : F1.HasKind d a .star) (kt : F1.HasKind d t .star) (slot : g[i]? = some a)
    (ord : Ordinary d [a] (.var 0) t) : F1.HasType d g (.var i) t := by
  have wf : SubjectPreservation.WellFormed d [a] := by simpa [SubjectPreservation.WellFormed] using ka
  have lowered := ord.exact_typing ctx wf kt
  have subst := SubjectPreservation.typing_subst lowered wf (g' := g) (s := fun _ => .var i)
  have lookup : SubjectPreservation.TypedSub d [a] g (fun _ => .var i) := by
    intro j b here
    cases j with
    | zero => cases Option.some.inj here; exact .var slot ka
    | succ j => simp at here
  exact subst lookup

private theorem elim_kind (chain : LookupNormalForm.Elim d a t) (ka : HasKind d a .star) :
    HasKind d t .star := by
  induction chain with
  | base => exact ka
  | inst _ hk ih => exact kind_inst (LocalTrace.unAll ih) hk
  | conv _ _ hk _ => exact hk

private theorem bottom_first : F1.HasKind d FreeHeadLowering.bottom .star := .all (.var rfl)

private def constantArgs (ks : List Kind) : List Ty :=
  ks.map (fun k => LookupHeads.constantAt k FreeHeadLowering.bottom)

private theorem constants_typed (d : List Kind) (ks : List Kind) :
    Arguments d ks (constantArgs ks) := by
  induction ks with
  | nil => exact .nil
  | cons k ks ih => exact .cons (LookupHeads.constantAt_kind k bottom_first) ih

/-- At a high call the head is either an original leading binder, an arrow,
or a constructor variable. A variable in the consumed prefix can be set to
a constant returning ∀X.X. A variable from the ambient kind context is
rigid and cannot expose a universal quantifier. -/
private theorem advance (p : PrefixUse d g m (.all q c)) (ka : HasKind d a q) :
    Progress d g m (instantiate c a) := by
  obtain ⟨ks, body, xs, kind, low, normal, args, cv, rebuild⟩ := p
  rcases LookupHeads.omega_proper_cases normal kind with ⟨j,b,rfl⟩ | ⟨u,v,rfl⟩ | ⟨i,k,spine⟩
  · exact .inr (consume_all kind low normal args cv rebuild ka)
  · exact (NormalInversion.arrow_not_all cv).elim
  · by_cases localHead : i < ks.length
    · have slot := spine.lookup
      rw [List.getElem?_append_left localHead] at slot
      have index : ks.get ⟨i,localHead⟩ = k := by
        rw [List.getElem?_eq_getElem localHead] at slot
        exact Option.some.inj slot
      have headChoice : prefixSub (constantArgs ks) i =
          LookupHeads.constantAt k FreeHeadLowering.bottom := by
        exact (prefixSub_map_get _ ks ⟨i,localHead⟩).trans
          (congrArg (fun j => LookupHeads.constantAt j FreeHeadLowering.bottom) index)
      obtain ⟨value, good⟩ := rebuild _ (constants_typed d ks)
      have eq := spine.sub_constant_any_proper _ headChoice (bottom_first (d := []))
      exact .inl ⟨.conv value eq (F1.Embedding.hasKind_embed bottom_first), good⟩
    · have hlen := args.length_eq
      have atTail := prefix_tail xs (i - xs.length)
      have pos : xs.length + (i - xs.length) = i := by omega
      rw [pos] at atTail
      exact (spine.sub_variable_not_all _ atTail cv).elim


private theorem elim_replay (chain : LookupNormalForm.Elim d a t) (base : Ordinary d g m a)
    (hp : HasKind d p .star) (np : BetaNormal p) (low : lowPrefix p = true)
    (cv : Conv a p) : Ordinary d g m t := by
  have ready : Progress d g m t := by
    induction chain with
    | base => exact .inr (start hp np low cv base)
    | inst _ hk ih =>
      rcases ih with bot | rest
      · exact .inl bot
      · exact advance rest hk
    | conv _ eq _ ih => exact ih.convert eq
  obtain ⟨h, _⟩ := base
  have kt := elim_kind chain (proper h.typing)
  exact ready.elim (fun bot => from_bottom bot kt) (fun rest => finish rest kt)

private theorem replay_normal (chain : LookupNormalForm.NormalUse d a t) (base : Ordinary d g m a)
    (hp : HasKind d p .star) (np : BetaNormal p) (low : lowPrefix p = true)
    (cv : Conv a p) : Ordinary d g m t := by
  induction chain generalizing g p with
  | elim e => exact elim_replay e base hp np low cv
  | @gen q d b t A inner eq hk ih =>
    obtain ⟨v, ok⟩ := base
    have shifted := LocalReduction.under_kind v ok q
    have kp : HasKind (q :: d) (p.rename Nat.succ) .star :=
      ProducersSyntax.omega_rename (r := Nat.succ) hp (fun {_ _} look => look)
    obtain ⟨body, good⟩ := ih shifted kp (normalRename np _) ((lowPrefix_rename _ _).trans low)
      (convRename cv Nat.succ)
    exact ⟨.conv (.gen body) eq hk, good⟩

/-- Any ordinarily typed subject at a declaration with a low leading prefix
can replay every normalized chain, at the exact same output type. -/
theorem replay_prefix (chain : LookupNormalForm.NormalUse d a t) (base : Ordinary d g m a)
    (ka : HasKind d a .star) (ok : prefixOK ka = true) : Ordinary d g m t :=
  replay_normal chain base (key_kind ka) (key ka).property.1 ok (key ka).property.2

/-- The check applies to every lookup, including locally bound variables. -/
theorem variable_prefix_replay (source : HasType d g (.var i) t) (slot : g[i]? = some a)
    (ka : HasKind d a .star) (ok : prefixOK ka = true) : Ordinary d g (.var i) t :=
  replay_prefix (LookupNormalForm.of_hasType source rfl slot) ⟨.var slot ka, rfl⟩ ka ok

/-- A declaration with a first-order representative always admits exact replay. -/
theorem replay (chain : LookupNormalForm.NormalUse d a t) (base : Ordinary d g m a)
    (hp : F1.HasKind d p .star) (cv : Conv a p) : Ordinary d g m t := by
  let n := key (F1.Embedding.hasKind_embed hp)
  have kn := (F1.conv_wellKinded (ConversionReflection.key_in_f1 hp)).2
  exact replay_normal chain base (F1.Embedding.hasKind_embed kn) n.property.1 (lowPrefix_first kn)
    (cv.trans n.property.2)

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
