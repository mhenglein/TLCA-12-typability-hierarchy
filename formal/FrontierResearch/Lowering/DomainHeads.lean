import FrontierResearch.Lowering.IdentityDomainClass
import FrontierResearch.Lowering.LookupNormalForm
import FrontierResearch.Lowering.LookupHeads
import FrontierResearch.Lowering.FreeHeadLowering

/-! After opening the universal prefix of a normal domain of the identity,
only a head bound in that prefix can expose a further outer universal.
The result holds in an arbitrary ambient kind context. -/
namespace FrontierResearch.Lowering.DomainHeads

open Problem5 Problem5.Omega ConversionCore ConversionNormal LocalKinding
open FiniteClients OpenObservations LookupHeads LookupNormalForm

/-- Actual constructor arguments in innermost-binder-first order. -/
inductive Arguments (d : List Kind) : List Kind → List Ty → Prop where
  | nil : Arguments d [] []
  | cons : HasKind d x k → Arguments d ks xs → Arguments d (k :: ks) (x :: xs)

private theorem Arguments.length_eq (a : Arguments d ks xs) : xs.length = ks.length := by
  induction a <;> simp_all

/-- Consume the whole prefix using these well-kinded arguments. The ambient
context and the raw term are preserved. -/
theorem Arguments.apply (a : Arguments d ks xs) (h : HasType d g m (quantify ks b)) :
    HasType d g m (b.subst (prefixSub xs)) := by
  induction a generalizing b with
  | nil => simpa only [prefixSub, tyIdentity, quantify] using h
  | @cons x k _ as hx _ ih =>
    rw [← instantiate_prefix]
    exact .inst (ih (b := .all k b) h) hx

private theorem domain_kind (hb : HasKind (ks ++ d) b .star) : HasKind d (quantify ks b) .star := by
  induction ks generalizing b with
  | nil => exact hb
  | cons k ks ih => exact ih (b := .all k b) (.all hb)

private theorem constants (d ks : List Kind) (hT : F1.HasKind [] T .star) :
    Arguments d ks (ks.map (fun k => constantAt k T)) := by
  induction ks with
  | nil => exact .nil
  | cons k ks ih => exact .cons (constantAt_kind k hT) ih

/-- The head variable belongs to one of the quantified argument slots. -/
def BoundHead (ks d : List Kind) (b : Ty) : Prop :=
  ∃ i h, i < ks.length ∧ HeadSpine (ks ++ d) i h .star b

private theorem set_head (head : BoundHead ks d b) (hT : F1.HasKind [] T .star) :
    Conv (b.subst (prefixSub (ks.map (fun k => constantAt k T)))) T := by
  obtain ⟨i, h, hi, sp⟩ := head
  have slot := sp.lookup
  rw [List.getElem?_append_left hi, List.getElem?_eq_getElem hi] at slot
  apply sp.sub_constant_any_proper _ _ hT
  exact (prefixSub_map_get _ ks ⟨i,hi⟩).trans
    (congrArg (fun k => constantAt k T) (Option.some.inj slot))

private theorem tail_slot (xs : List Ty) (j : Nat) : prefixSub xs (xs.length + j) = .var j := by
  induction xs with
  | nil => simp [prefixSub]
  | cons _ xs ih => simpa [prefixSub, Nat.succ_add] using ih

private theorem stable (normal : BetaNormal b) (kb : HasKind (ks ++ d) b .star)
    (core : ∀ k u, b ≠ .all k u) (rigid : ¬ BoundHead ks d b)
    (args : Arguments d ks xs) : ∀ q u, ¬ Conv (b.subst (prefixSub xs)) (.all q u) := by
  intro q u cv
  rcases omega_proper_cases normal kb with ⟨k, body, eq⟩ | ⟨a,c,rfl⟩ | ⟨i,h,sp⟩
  · exact core k body eq
  · exact NormalInversion.arrow_not_all cv
  · have outside : ks.length ≤ i := Nat.le_of_not_gt (fun hi => rigid ⟨i,h,hi,sp⟩)
    have pos : xs.length + (i - ks.length) = i := by rw [args.length_eq]; omega
    exact sp.sub_variable_not_all _ (pos ▸ tail_slot xs (i - ks.length)) cv

private abbrev bottom := FreeHeadLowering.bottom
private theorem bottom_first : F1.HasKind [] bottom .star := .all (.var rfl)

/-- A new universal can be exposed by a complete list of actual arguments
exactly when the domain body has a head bound by that list. -/
theorem exposes_iff (normal : BetaNormal b) (kb : HasKind (ks ++ d) b .star)
    (core : ∀ k u, b ≠ .all k u) :
    (∃ xs q u, Arguments d ks xs ∧ Conv (b.subst (prefixSub xs)) (.all q u)) ↔
    BoundHead ks d b := by
  constructor
  · rintro ⟨xs,q,u,args,eq⟩
    exact Classical.byContradiction (fun h => stable normal kb core h args q u eq)
  · intro head
    exact ⟨_, .star, .var 0, constants d ks bottom_first, set_head head bottom_first⟩

/-- A term with a bound-head declaration can supply every proper result.
The chosen constants first give that same raw term the type ∀X.X. -/
theorem supply_any (base : HasType d g m (quantify ks b)) (head : BoundHead ks d b)
    (kt : HasKind d t .star) : HasType d g m t := by
  have src := (constants d ks bottom_first).apply base
  have empty := HasType.conv src (set_head head bottom_first)
    (ProducersSyntax.omega_closed (F1.Embedding.hasKind_embed bottom_first))
  exact .inst empty kt

/-- A normalized variable elimination carries a remaining part of the original
prefix and a kind-correct assignment for all binders it has already consumed. -/
private theorem elimination (normal : BetaNormal b) (kb : HasKind (ks ++ d) b .star)
    (core : ∀ k u, b ≠ .all k u) (rigid : ¬ BoundHead ks d b)
    (decl : Conv (quantify ks b) a) (h : Elim d a t) :
    ∃ keep done_ xs, ks = keep ++ done_ ∧ Arguments d done_ xs ∧
      Conv ((quantify keep b).subst (prefixSub xs)) t := by
  induction h with
  | base => exact ⟨ks, [], [], (List.append_nil _).symm, .nil, by
      change Conv ((quantify ks b).subst Ty.var) a
      rw [tyIdentity]
      exact decl⟩
  | conv _ eq _ ih =>
    obtain ⟨keep, tail, xs, same, args, prior⟩ := ih
    exact ⟨keep, tail, xs, same, args, prior.trans eq⟩
  | @inst q body x _ kx ih =>
    obtain ⟨keep, tail, xs, same, args, prior⟩ := ih
    rcases keep.eq_nil_or_concat with rfl | ⟨rest,k,last⟩
    · have done_eq : ks = tail := by simpa using same
      subst tail
      exact (stable normal kb core rigid args _ _ prior).elim
    · rw [last, List.concat_eq_append, IdentityDomainClass.quantify_append] at prior
      obtain ⟨rfl, parts⟩ := NormalInversion.all_parts prior
      refine ⟨rest, k :: tail, x :: xs, ?_, .cons kx args, ?_⟩
      · simpa [last, List.concat_eq_append, List.append_assoc] using same
      · rw [← instantiate_prefix]
        exact Rigid.raw_sub parts (oneSub x)

/-- With an arrow or external head every lookup at a result that cannot
convert to a universal consumes exactly the domain's prefix, up to β. -/
theorem direct (normal : BetaNormal b) (kb : HasKind (ks ++ d) b .star)
    (core : ∀ k u, b ≠ .all k u) (rigid : ¬ BoundHead ks d b)
    (decl : Conv (quantify ks b) a) (look : HasType d [a] (.var 0) t) (target : ∀ q u, ¬ Conv (.all q u) t) :
    ∃ xs, Arguments d ks xs ∧ Conv (b.subst (prefixSub xs)) t := by
  cases of_hasType look rfl (by rfl) with
  | gen _ eq _ => exact (target _ _ eq).elim
  | elim e =>
    obtain ⟨keep, done_, xs, same, args, cv⟩ := elimination normal kb core rigid decl e
    rcases keep.eq_nil_or_concat with rfl | ⟨rest,k,last⟩
    · have eq : ks = done_ := by simpa using same
      exact ⟨xs, eq ▸ args, cv⟩
    · rw [last, List.concat_eq_append, IdentityDomainClass.quantify_append] at cv
      exact (target k _ cv).elim

/-- Normalize any raw proper domain before inspecting it. With an internal
head it can supply every proper result. Otherwise every terminal lookup is
a single simultaneous substitution into its normal body. -/
theorem classify (ka : HasKind d a .star) :
    ∃ ks b, Conv a (quantify ks b) ∧ HasKind (ks ++ d) b .star ∧
      BetaNormal b ∧ IdentityDomain.NoUniversal b ∧
      ((BoundHead ks d b ∧ ∀ {r}, HasKind d r .star → HasType d [a] (.var 0) r) ∨
       (¬ BoundHead ks d b ∧ ∀ {r}, HasType d [a] (.var 0) r →
        IdentityDomain.NoUniversal r →
        ∃ xs, Arguments d ks xs ∧ Conv (b.subst (prefixSub xs)) r)) := by
  let nf := ConversionKeys.key ka
  obtain ⟨ks, b, shape, kb, normal, terminal⟩ :=
    IdentityDomainClass.strip (LocalKinding.key_kind ka) nf.property.1
  have decl : Conv a (quantify ks b) := shape ▸ nf.property.2
  refine ⟨ks, b, decl, kb, normal, terminal, ?_⟩
  by_cases head : BoundHead ks d b
  · refine Or.inl ⟨head, ?_⟩
    intro r kr
    have base := HasType.conv (HasType.var (g := [a]) (i := 0) rfl ka) decl (domain_kind kb)
    exact supply_any base head kr
  · refine Or.inr ⟨head, ?_⟩
    intro r use endType
    apply direct normal kb (fun q u eq => terminal q u (eq ▸ Conv.refl)) head decl.sym use
    exact fun q u cv => endType q u cv.sym

/-- A computation that reaches a lambda cannot be an operand at a domain
with a bound head. A variable assumption can still have that declaration. -/
theorem no_lambda_operand (steps : Subject.Steps m (.lam body))
    (wf : ∀ u ∈ g, HasKind d u .star) (kb : HasKind (ks ++ d) b .star)
    (decl : Conv a (quantify ks b)) (head : BoundHead ks d b) : ¬ HasType d g m a := by
  intro use
  apply FreeHeadLowering.lambda_endpoint_not_bottom steps wf
  exact supply_any (.conv use decl (domain_kind kb)) head
    (ProducersSyntax.omega_closed (F1.Embedding.hasKind_embed bottom_first))

/-- A first-order variable declaration with an internal head can be used
at any first-order endpoint in the same open first-order context. -/
theorem first_lookup_any (first : F1.FirstContext d) (ka : F1.HasKind d a .star)
    (kb : HasKind (ks ++ d) b .star) (decl : Conv a (quantify ks b))
    (head : BoundHead ks d b) (kr : F1.HasKind d r .star) :
    F1.HasType d [a] (.var 0) r := by
  apply (ExactLookup.variable_iff (i := 0) first rfl ka kr).mp
  have src := HasType.var (i := 0) (g := [a]) rfl (F1.Embedding.hasKind_embed ka)
  exact supply_any (.conv src decl (domain_kind kb)) head (F1.Embedding.hasKind_embed kr)

end FrontierResearch.Lowering.DomainHeads
