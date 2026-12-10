import FrontierResearch.Lowering.OpenObservations

/-! Domain/result inversion for the identity.

The useful distinction is between a type which is merely not written with an
outer `all`, and a type which is not convertible to any outer `all`.  The
second statement is stable under arbitrary constructor conversions and is the
one needed by the lookup proof.  Once both endpoints of the identity's arrow
are in this class, its body cannot have performed a type instantiation or a
leading generalisation: the endpoints must be convertible.

The last part records a small but important replacement theorem.  If the
identity is used at `D -> R`, with both endpoints non-polymorphic at the root,
then the canonical identity scheme `U = forall X. X -> X` can replace the
whole declaration for every first-order client.  A separate one-binder
variant handles the vacuous result quantifier `D -> forall q. D`; there the
right replacement is the padded scheme `forall Z. Z -> forall q. Z`.
-/
namespace FrontierResearch.Lowering.IdentityDomain

open Problem5 Problem5.Omega
open ConversionCore LocalKinding
open LookupNormalForm
open OpenObservations
open ExactLookup
open FiniteClients (renameDepth liftSubN liftSubN_at oneSub)

/-- A type has no conversion to a leading universal.  This is stronger than
the surface-syntax test `t ≠ .all _ _`, because it also rules out a hidden
universal behind a constructor beta-redex. -/
def NoUniversal (t : Ty) : Prop :=
  ∀ q b, ¬ Conv t (.all q b)

private theorem elim_conv_or_universal {d : List Kind} {a t : Ty}
    (h : Elim d a t) :
    Conv a t ∨ ∃ q b, Conv a (.all q b) := by
  induction h with
  | base => exact .inl .refl
  | inst h _ ih =>
      rcases ih with same | universal
      · exact .inr ⟨_, _, same⟩
      · exact .inr universal
  | conv h cv _ ih =>
      rcases ih with same | universal
      · exact .inl (same.trans cv)
      · exact .inr universal

/-- A lookup from a declaration with no universal conversion has only one
possible endpoint, unless the requested endpoint itself is universal. -/
theorem lookup_conv_of_no_universal {d : List Kind} {a t : Ty}
    {g : List Ty} (h : HasType d g (.var 0) t)
    (slot : g[0]? = some a)
    (ha : NoUniversal a) (ht : NoUniversal t) : Conv a t := by
  have normal := of_hasType h rfl slot
  induction normal with
  | elim core =>
      rcases elim_conv_or_universal core with same | universal
      · exact same
      · rcases universal with ⟨q, b, cv⟩
        exact (ha q b cv).elim
  | gen _ cv _ =>
      exact (ht _ _ (Conv.sym cv)).elim

/-- The body of an identity typed at an arrow exposes its exact domain and
result.  If neither endpoint can become a universal, the endpoint types are
convertible.  The source proof may use arbitrary higher-order constructors. -/
theorem identity_endpoints {d : List Kind} {g : List Ty} {a b : Ty}
    (source : HasType d g Term.identity (.arr a b))
    (well : ∀ t ∈ g, HasKind d t .star)
    (ka : HasKind d a .star) (kb : HasKind d b .star)
    (ha : NoUniversal a) (hb : NoUniversal b) : Conv a b := by
  apply lookup_conv_of_no_universal
    (IdentityLookup.body_lookup (g := g) source well ka kb) (by rfl) ha hb

/-- Closed convenience form of `identity_endpoints`. -/
theorem closed_identity_endpoints {a b : Ty}
    (source : HasType [] [] Term.identity (.arr a b))
    (ha : NoUniversal a) (hb : NoUniversal b) : Conv a b := by
  have kind := LocalKinding.proper source
  cases kind with
  | arr ka kb =>
      exact identity_endpoints source (by simp) ka kb ha hb

private abbrev U : Ty := Rigid.unitTy

private theorem unit_shift : U.rename Nat.succ = U := by rfl

private theorem unit_renameDepth : ∀ n, renameDepth n U = U := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih => simp [renameDepth, ih, unit_shift]

private theorem unit_kind : F1.HasKind [] U .star :=
  .all (.arr (.var rfl) (.var rfl))

private theorem close_over_u {ks : List Kind} {b : Ty}
    (h : HasType ks [U] (.var 0) b) :
    HasType [] [U] (.var 0) (quantify ks b) := by
  induction ks generalizing b with
  | nil => exact h
  | cons k ks ih =>
      apply ih (b := .all k b)
      apply HasType.gen (g := [U])
      simp only [List.map_cons, List.map_nil]
      rw [unit_shift]
      exact h

private theorem unit_to_quantified_arrow {ks : List Kind} {a b : Ty}
    (ka : HasKind ks a .star) (kb : HasKind ks b .star)
    (eq : Conv a b) :
    HasType [] [U] (.var 0) (quantify ks (.arr a b)) := by
  have ku : HasKind ks U .star :=
    ProducersSyntax.omega_closed (F1.Embedding.hasKind_embed unit_kind)
  have base : HasType ks [U] (.var 0) U := .var rfl ku
  have applied := HasType.inst base ka
  have converted : HasType ks [U] (.var 0) (.arr a b) := by
    apply HasType.conv applied
    · simpa only [instantiate, Ty.subst] using (Conv.arr (a := a) (b := a)
        (c := a) (d := b) .refl eq)
    · exact .arr ka kb
  exact close_over_u converted

/-- Reinsert the normalized lookup operations into a supplied declaration. -/
private theorem apply_use {d : List Kind} {a t : Ty} {m : Term} {g : List Ty}
    (normal : NormalUse d a t) (supplier : HasType d g m a) :
    HasType d g m t := by
  induction normal generalizing g with
  | elim e =>
      induction e with
      | base => exact supplier
      | inst _ hk ih => exact .inst ih hk
      | conv _ cv hk ih => exact .conv ih cv hk
  | gen body cv hk ih =>
      exact .conv (.gen (ih (PointwiseSource.under_binder supplier _))) cv hk

/-- Every exact first-order client of a closed identity declaration in the
non-universal endpoint case can use `U` instead.  The proof transports the
request through a direct Fω lookup from `U`, then uses `variable_iff` to check
the same exact client in F₁. -/
theorem unit_replaces_closed_clients {ks : List Kind} {a b t : Ty}
    (source : HasType [] [] Term.identity (quantify ks (.arr a b)))
    (ka : HasKind ks a .star) (kb : HasKind ks b .star)
    (ha : NoUniversal a) (hb : NoUniversal b)
    (kt : F1.HasKind [] t .star)
    (request : HasType [] [quantify ks (.arr a b)] (.var 0) t) :
    F1.HasType [] [U] (.var 0) t := by
  have opened := open_prefix source
  have eq := identity_endpoints opened (by simp) ka kb ha hb
  have fromU := unit_to_quantified_arrow ka kb eq
  have moved := apply_use (of_hasType request rfl rfl) fromU
  exact (ExactLookup.variable_iff (g := [U]) (i := 0)
    (ctx := (show F1.FirstContext [] from trivial)) rfl unit_kind kt).mp moved

/-! ## One vacuous result binder

The next declaration is the first nontrivial padded case.  It is written
explicitly rather than hiding the de Bruijn shift: the outer `Z` is index 1
under the result binder `q`. -/

def paddedOne (q : Kind) : Ty :=
  .all .star (.arr (.var 0) (.all q (.var 1)))

theorem paddedOne_kind [F1.FirstKind q] : F1.HasKind [] (paddedOne q) .star := by
  apply F1.HasKind.all
  apply F1.HasKind.arr
  · exact .var rfl
  · apply F1.HasKind.all
    exact .var (i := 1) (by simp)

theorem paddedOne_identity [F1.FirstKind q] :
    F1.HasType [] [] Term.identity (paddedOne q) := by
  apply F1.HasType.gen
  apply F1.HasType.lam
  · exact .var rfl
  · apply F1.HasType.gen
    have hk : F1.HasKind [q, .star] (.var 1) .star := .var (by simp)
    have hv : F1.HasType [q, .star] [.var 1] (.var 0) (.var 1) :=
      .var rfl hk
    simpa only [List.map, Ty.rename] using hv

private theorem paddedOne_to_arrow {d : List Kind} {a : Ty} {q : Kind}
    [F1.FirstKind q]
    (ha : HasKind [] a .star) :
    HasType d [paddedOne q] (.var 0) (.arr a (.all q a)) := by
  have base : HasType d [paddedOne q] (.var 0) (paddedOne q) :=
    .var rfl (ProducersSyntax.omega_closed (F1.Embedding.hasKind_embed
      (paddedOne_kind (q := q))))
  have applied := HasType.inst base (ProducersSyntax.omega_closed ha)
  have closed : a.rename Nat.succ = a := by
    rw [← ConversionNormal.substVarRename]
    exact Shared.closed_omega_sub ha _
  have eq : Conv (instantiate (.arr (.var 0) (.all q (.var 1))) a)
      (.arr a (.all q a)) := by
    simpa [instantiate, Ty.subst, liftSub, closed] using
      (Conv.refl (a := .arr a (.all q a)))
  have targetKind : HasKind d (.arr a (.all q a)) .star := by
    exact .arr (ProducersSyntax.omega_closed ha)
      (.all (ProducersSyntax.omega_closed ha))
  exact .conv applied eq targetKind

/-- If the residual codomain is a vacuous first-order universal, the padded
scheme `forall Z. Z -> forall q. Z` supplies the original arrow.  Therefore
every F₁ client obtainable from that arrow can use the same padded
declaration.  The source identity is retained as a premise to make the
replacement theorem match the TLCA declaration problem. -/
theorem paddedOne_replaces_closed_clients [F1.FirstKind q]
    {a t : Ty} (_source : HasType [] [] Term.identity (.arr a (.all q a)))
    (ha : HasKind [] a .star) (kt : F1.HasKind [] t .star)
    (request : HasType [] [.arr a (.all q a)] (.var 0) t) :
    F1.HasType [] [paddedOne q] (.var 0) t := by
  have toArrow := paddedOne_to_arrow (d := []) (q := q) ha
  have moved := apply_use (of_hasType request rfl rfl) toArrow
  have pk : F1.HasKind [] (paddedOne q) .star := paddedOne_kind
  exact (ExactLookup.variable_iff (g := [paddedOne q]) (i := 0)
    (ctx := (show F1.FirstContext [] from trivial)) rfl pk kt).mp moved

/-! ## Checked controls

The positive control uses one vacuous first-order result binder.  The second
one puts the polymorphic type `U` *inside* the arrow domain, so the endpoint
result concerns the head of the domain and allows inner polymorphism. -/

theorem paddedOne_positive_control :
    F1.HasType [] [] Term.identity (paddedOne .star) ∧
      F1.HasType [] [paddedOne .star] (.var 0)
        (.arr U (.all .star U)) := by
  have ku : HasKind [] U .star := F1.Embedding.hasKind_embed unit_kind
  have source : HasType [] [] Term.identity (.arr U (.all .star U)) := by
    apply HasType.lam ku
    apply HasType.gen
    exact .var rfl (ProducersSyntax.omega_closed ku)
  have ka : F1.HasKind [] U .star := unit_kind
  have kuF : F1.HasKind [.star] U .star := .all (.arr (.var rfl) (.var rfl))
  have kt : F1.HasKind [] (.arr U (.all .star U)) .star :=
    .arr ka (.all kuF)
  have ktOmega : HasKind [] (.arr U (.all .star U)) .star :=
    .arr ku (.all (ProducersSyntax.omega_closed ku))
  refine ⟨paddedOne_identity, ?_⟩
  exact paddedOne_replaces_closed_clients source ku kt (.var rfl ktOmega)

theorem inner_polymorphic_control :
    Omega.HasType [] [] Term.identity (.arr (.arr U U) (.arr U U)) ∧
      F1.HasType [] [] Term.identity (.arr (.arr U U) (.arr U U)) ∧
      F1.HasType [] [U] (.var 0) (.arr (.arr U U) (.arr U U)) := by
  have ku : HasKind [] U .star := F1.Embedding.hasKind_embed unit_kind
  have ka : HasKind [] (.arr U U) .star := .arr ku ku
  have source : HasType [] [] Term.identity (.arr (.arr U U) (.arr U U)) :=
    .lam ka (.var rfl ka)
  have noAll : NoUniversal (.arr U U) := by
    intro q b cv
    exact NormalInversion.arrow_not_all cv
  have firstKa : F1.HasKind [] (.arr U U) .star := .arr unit_kind unit_kind
  have firstSource : F1.HasType [] [] Term.identity (.arr (.arr U U) (.arr U U)) :=
    .lam firstKa (.var rfl firstKa)
  have targetOmega : HasKind [] (.arr (.arr U U) (.arr U U)) .star :=
    .arr ka ka
  have targetFirst : F1.HasKind [] (.arr (.arr U U) (.arr U U)) .star :=
    .arr firstKa firstKa
  have client := unit_replaces_closed_clients (ks := []) source ka ka noAll noAll
    targetFirst (.var rfl targetOmega)
  exact ⟨source, firstSource, client⟩

/-- A higher-order result binder is not admitted by F₁'s kind grammar.  The
padded construction is therefore intentionally limited to first-order `q`;
the source calculus can still type the corresponding raw scheme. -/
theorem paddedOne_high_rejected :
    ¬ F1.HasKind [] (paddedOne Rigid.high) .star := by
  intro h
  cases h with
  | all body =>
      cases body with
      | arr _ codomain =>
          cases codomain with
          | all _ => exact F1.not_firstKind_order_two inferInstance

/-! ## Arbitrary finite vacuous prefixes

For a finite result prefix, `quantify qs t` binds the entries of `qs` from
the inside out.  The helper below generalizes a proof whose term context has
already been shifted by the whole prefix. -/

private theorem quantify_kind_f1 {qs : List Kind} {d : List Kind} {t : Ty}
    (first : ∀ k ∈ qs, F1.FirstKind k)
    (ht : F1.HasKind (qs ++ d) t .star) :
    F1.HasKind d (quantify qs t) .star := by
  induction qs generalizing d t with
  | nil => simpa [quantify] using ht
  | cons q qs ih =>
      letI : F1.FirstKind q := first q (by simp)
      apply ih (d := d) (t := .all q t)
      · intro k hk
        exact first k (by simp [hk])
      · exact .all ht

/-- Close a prefix of fresh type variables over the correspondingly weakened assumptions. -/
theorem generalize_prefix_omega {qs : List Kind} {d : List Kind}
    {g : List Ty} {m : Term} {b : Ty}
    (h : HasType (qs ++ d) (g.map (renameDepth qs.length)) m b) :
    HasType d g m (quantify qs b) := by
  induction qs generalizing d g m b with
  | nil => simpa [renameDepth, quantify] using h
  | cons q qs ih =>
      apply ih (d := d) (g := g) (m := m) (b := .all q b)
      apply HasType.gen
      simpa [List.map_map, Function.comp_def, renameDepth,
        Nat.succ_eq_add_one] using h

private theorem renameDepth_var_zero (n : Nat) :
    renameDepth n (.var 0) = .var n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [renameDepth]
      rw [ih]
      rfl

def padded (qs : List Kind) : Ty :=
  .all .star (.arr (.var 0) (quantify qs (.var qs.length)))

theorem padded_kind {qs : List Kind}
    (first : ∀ k ∈ qs, F1.FirstKind k) :
    F1.HasKind [] (padded qs) .star := by
  apply F1.HasKind.all
  apply F1.HasKind.arr
  · exact .var rfl
  · apply quantify_kind_f1 first
    exact .var (by simp)

private theorem padded_source {qs : List Kind} :
    HasType [] [] Term.identity (padded qs) := by
  have body : HasType (qs ++ [.star]) [.var qs.length] (.var 0)
      (.var qs.length) := .var (by simp) (.var (by simp))
  have body' : HasType (qs ++ [.star])
      ([.var 0].map (renameDepth qs.length)) (.var 0) (.var qs.length) := by
    simpa [renameDepth_var_zero] using body
  have lifted := generalize_prefix_omega (qs := qs) (d := [.star])
    (g := [.var 0]) (m := .var 0) body'
  exact .gen (.lam (.var rfl) lifted)

theorem padded_identity {qs : List Kind}
    (first : ∀ k ∈ qs, F1.FirstKind k) :
    F1.HasType [] [] Term.identity (padded qs) := by
  have source := padded_source (qs := qs)
  exact (IdentityLookup.identity_iff (ctx := (show F1.FirstContext [] from trivial))
    (well := by simp) (padded_kind first)).mp source

theorem quantify_subst {qs : List Kind} {t : Ty} {s : Nat → Ty} :
    (quantify qs t).subst s = quantify qs (t.subst (liftSubN qs.length s)) := by
  induction qs generalizing t s with
  | nil => rfl
  | cons q qs ih =>
      simpa [quantify, Ty.subst, liftSubN, List.map_map, Function.comp_def,
        Nat.succ_eq_add_one] using (ih (t := .all q t) (s := s))

private theorem quantify_kind_omega {qs : List Kind} {d : List Kind} {t : Ty}
    (ht : HasKind (qs ++ d) t .star) :
    HasKind d (quantify qs t) .star := by
  induction qs generalizing d t with
  | nil => simpa [quantify] using ht
  | cons q qs ih =>
      apply ih (d := d) (t := .all q t)
      exact .all ht

private theorem closed_renameDepth {a : Ty} (ha : HasKind [] a .star) :
    ∀ n, renameDepth n a = a := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [renameDepth, ih]
      rw [← ConversionNormal.substVarRename]
      exact Shared.closed_omega_sub ha _

private theorem quantify_var_subst {qs : List Kind} {a : Ty}
    (ha : HasKind [] a .star) :
    (quantify qs (.var qs.length)).subst (oneSub a) = quantify qs a := by
  rw [quantify_subst]
  have h_at : liftSubN qs.length (oneSub a) qs.length =
      renameDepth qs.length a := by
    simpa [oneSub] using (liftSubN_at qs.length (oneSub a) 0)
  have body : (Ty.var qs.length).subst (liftSubN qs.length (oneSub a)) = a := by
    change liftSubN qs.length (oneSub a) qs.length = a
    rw [h_at, closed_renameDepth ha]
  rw [body]

/-- The padded scheme specializes to an arrow with any closed domain, with
the same finite vacuous result prefix. -/
private theorem padded_to_result_arrow {qs : List Kind} {a : Ty}
    (ha : HasKind [] a .star) :
    HasType [] [padded qs] (.var 0) (.arr a (quantify qs a)) := by
  have kp : HasKind [] (padded qs) .star :=
    .all (.arr (.var rfl) (by
      apply quantify_kind_omega
      exact .var (by simp)))
  have base : HasType [] [padded qs] (.var 0) (padded qs) := .var rfl kp
  have applied := HasType.inst base ha
  have targetKind : HasKind [] (.arr a (quantify qs a)) .star := by
    exact .arr ha (quantify_kind_omega (ProducersSyntax.omega_closed ha))
  apply HasType.conv applied
  · change Conv (.arr a ((quantify qs (.var qs.length)).subst (oneSub a)))
      (.arr a (quantify qs a))
    rw [quantify_var_subst ha]
    exact .refl
  · exact targetKind

/-- Arbitrarily many first-order result binders can be padded at once.  The
single declaration is still chosen before the client result. -/
theorem padded_replaces_closed_clients {qs : List Kind}
    (first : ∀ k ∈ qs, F1.FirstKind k)
    {a t : Ty}
    (_source : HasType [] [] Term.identity (.arr a (quantify qs a)))
    (ha : HasKind [] a .star) (kt : F1.HasKind [] t .star)
    (request : HasType [] [.arr a (quantify qs a)] (.var 0) t) :
    F1.HasType [] [padded qs] (.var 0) t := by
  have toArrow := padded_to_result_arrow (qs := qs) ha
  have moved := apply_use (of_hasType request rfl rfl) toArrow
  have pk : F1.HasKind [] (padded qs) .star := padded_kind first
  exact (ExactLookup.variable_iff (g := [padded qs]) (i := 0)
    (ctx := (show F1.FirstContext [] from trivial)) rfl pk kt).mp moved

theorem padded_many_control :
    F1.HasType [] [] Term.identity (padded [.star, .star]) ∧
      F1.HasType [] [padded [.star, .star]] (.var 0)
        (.arr U (quantify [.star, .star] U)) := by
  have first : ∀ k ∈ ([.star, .star] : List Kind), F1.FirstKind k := by
    intro k hk
    simp at hk
    subst k
    infer_instance
  have ku : HasKind [] U .star := F1.Embedding.hasKind_embed unit_kind
  have qku : F1.HasKind [.star, .star] U .star := Shared.closed_kind unit_kind
  have qcod : F1.HasKind [] (quantify [.star, .star] U) .star := by
    exact quantify_kind_f1 first qku
  have kt : F1.HasKind [] (.arr U (quantify [.star, .star] U)) .star :=
    .arr unit_kind qcod
  have ktOmega : HasKind [] (.arr U (quantify [.star, .star] U)) .star :=
    .arr ku (quantify_kind_omega (ProducersSyntax.omega_closed ku))
  have sourceBody : HasType ([.star, .star] : List Kind)
      ([U].map (renameDepth 2)) (.var 0) U := by
    simpa [unit_renameDepth] using
      (show HasType ([.star, .star] : List Kind) [U] (.var 0) U from
        .var rfl (ProducersSyntax.omega_closed ku))
  have sourceBody' : HasType ([.star, .star] : List Kind) [U]
      (.var 0) U := by
    simpa [unit_renameDepth] using sourceBody
  have sourceOpen := generalize_prefix_omega (qs := [.star, .star])
    (d := []) (g := [U]) (m := .var 0) sourceBody'
  have sourceOmega : HasType [] [] Term.identity
      (.arr U (quantify [.star, .star] U)) := .lam ku sourceOpen
  have sourceFirst := padded_identity first
  refine ⟨sourceFirst, ?_⟩
  exact padded_replaces_closed_clients first sourceOmega ku kt
    (.var rfl ktOmega)

end FrontierResearch.Lowering.IdentityDomain
