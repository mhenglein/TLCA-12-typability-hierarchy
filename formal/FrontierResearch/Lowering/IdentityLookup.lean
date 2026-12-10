import FrontierResearch.Lowering.ExactLookup
import FrontierResearch.Lowering.NormalInversion

/-! Exact retyping of the bare identity at a proper target.

The source proof may use arbitrary constructor instantiations.  We normalize
the proper target, expose the lambda's arrow or universal head, and use the
exact variable-lookup theorem on its body.  The only context change needed for
an arrow is replacing the source lambda domain by the proper target domain;
the two declarations are related by the source conversion supplied by lambda
inversion.
-/
namespace FrontierResearch.Lowering.IdentityLookup

open Problem5 Problem5.Omega
open ConversionCore ConversionNormal ConversionKeys LocalKinding
open ExactLookup LookupHeads NormalInversion

private abbrev WellFormed (d : List Kind) (g : List Ty) :=
  ∀ t ∈ g, Omega.HasKind d t .star

private abbrev Align (g G : List Ty) :=
  ∀ {i : Nat} {t : Ty}, g[i]? = some t →
    ∃ u, G[i]? = some u ∧ Omega.Conv t u

/-! Move an unrestricted Fω derivation across a pointwise-convertible term
context.  The target context is separately supplied as well-kinded, so the
result remains valid even when the source declaration is not itself an F₁
syntax tree. -/
private theorem transport (h : Omega.HasType d g m t) (align : Align g G)
    (well : WellFormed d G) : Omega.HasType d G m t := by
  induction h generalizing G with
  | var look hk =>
    obtain ⟨u, target, cv⟩ := align look
    exact Omega.HasType.conv
      (Omega.HasType.var target (well u (List.mem_of_getElem? target))) cv.sym hk
  | lam hk hb ih =>
    apply Omega.HasType.lam hk
    apply ih
    · intro i t look
      cases i with
      | zero => cases look; exact ⟨_, rfl, .refl⟩
      | succ i =>
        obtain ⟨u, target, cv⟩ := align (i := i) look
        exact ⟨u, by simpa using target, cv⟩
    · intro u mem
      rcases List.mem_cons.mp mem with rfl | tail
      · exact hk
      · exact well u tail
  | app hf hu ihf ihu => exact Omega.HasType.app (ihf align well) (ihu align well)
  | gen hb ih =>
    apply Omega.HasType.gen
    apply ih
    · intro i t look
      rw [List.getElem?_map] at look
      obtain ⟨v, source, rfl⟩ := Option.map_eq_some_iff.mp look
      obtain ⟨u, target, cv⟩ := align source
      exact ⟨u.rename Nat.succ, Finite.map_getElem? _ target,
        ConversionNormal.convRename cv Nat.succ⟩
    · intro u mem
      obtain ⟨v, source, rfl⟩ := List.mem_map.mp mem
      exact ProducersSyntax.omega_rename (well v source)
        (fun {_ _} look => look)
  | inst hb ha ih => exact Omega.HasType.inst (ih align well) ha
  | conv hb cv hk ih => exact Omega.HasType.conv (ih align well) cv hk

private theorem align_head (cv : Omega.Conv x a) : Align (x :: g) (a :: g) := by
  intro i t look
  cases i with
  | zero => cases look; exact ⟨a, rfl, cv⟩
  | succ i => exact ⟨t, by simpa using look, .refl⟩

private theorem well_head (ka : Omega.HasKind d a .star) (well : WellFormed d g) :
    WellFormed d (a :: g) := by
  intro t mem
  rcases List.mem_cons.mp mem with rfl | tail
  · exact ka
  · exact well t tail

private theorem well_shift (q : Kind) (well : WellFormed d g) :
    WellFormed (q :: d) (g.map (Ty.rename Nat.succ)) := by
  intro t mem
  obtain ⟨u, source, rfl⟩ := List.mem_map.mp mem
  exact ProducersSyntax.omega_rename (well u source)
    (fun {_ _} look => look)

/-- Inverting a lambda at a known arrow permits its body to use the exact
domain and result, even when its original derivation used conversion. -/
theorem body_at_arrow (source : Omega.HasType d g (.lam m) (.arr a b))
    (well : ∀ t ∈ g, Omega.HasKind d t .star)
    (ka : Omega.HasKind d a .star) (kb : Omega.HasKind d b .star) :
    Omega.HasType d (a :: g) m b := by
  obtain ⟨x,y,body,cx,cy⟩ := NormalInversion.arrow_lambda source
  exact .conv (transport body (align_head cx) (well_head ka well)) cy kb

/-- Invert an identity at an arrow and move its variable typing to the exact
domain and result. The two endpoints may be unrestricted Fω types. -/
theorem body_lookup (source : Omega.HasType d g Term.identity (.arr a b))
    (well : ∀ t ∈ g, Omega.HasKind d t .star)
    (ka : Omega.HasKind d a .star) (kb : Omega.HasKind d b .star) :
    Omega.HasType d (a :: g) (.var 0) b :=
  body_at_arrow source well ka kb

private theorem identity_normal (ctx : F1.FirstContext d) (well : WellFormed d g)
    {t : Ty} (kt : F1.HasKind d t .star)
    (hn : ConversionNormal.BetaNormal t)
    (source : Omega.HasType d g Term.identity t) :
    F1.HasType d g Term.identity t := by
  induction hn generalizing d g with
  | var =>
    rcases NormalInversion.lambda_normal_shape source .var with
      ⟨_, _, eq⟩ | ⟨_, _, eq⟩ <;> cases eq
  | arr hna hnb =>
    cases kt with
    | arr ka kb =>
      have bodyAt := body_lookup source well (F1.Embedding.hasKind_embed ka)
        (F1.Embedding.hasKind_embed kb)
      have bodyF := (ExactLookup.variable_iff ctx rfl ka kb).mp bodyAt
      exact .lam ka bodyF
  | @all b k hnb ih =>
    cases kt with
    | all kb =>
      have body := NormalInversion.lambda_all source
      have nextCtx : F1.FirstContext (k :: d) := ⟨inferInstance, ctx⟩
      have shifted := ih (d := k :: d) (g := g.map (Ty.rename Nat.succ))
        (ctx := nextCtx) (well := well_shift k well)
        kb body
      exact .gen shifted
  | abs hnb =>
    rcases NormalInversion.lambda_normal_shape source (.abs hnb) with
      ⟨_, _, eq⟩ | ⟨_, _, eq⟩ <;> cases eq
  | app hnf hna noAbs ihf iha =>
    rcases NormalInversion.lambda_normal_shape source (.app hnf hna noAbs) with
      ⟨_, _, eq⟩ | ⟨_, _, eq⟩ <;> cases eq

theorem identity_iff (ctx : F1.FirstContext d)
    (well : ∀ u ∈ g, Omega.HasKind d u .star)
    (kt : F1.HasKind d t .star) :
    Omega.HasType d g Term.identity t ↔ F1.HasType d g Term.identity t := by
  constructor
  · intro source
    let omegaKind : Omega.HasKind d t .star := F1.Embedding.hasKind_embed kt
    let normal := ConversionKeys.key omegaKind
    have normalKind : F1.HasKind d normal.val .star :=
      (F1.conv_wellKinded (ConversionReflection.key_in_f1 kt)).2
    have sourceNormal : Omega.HasType d g Term.identity normal.val :=
      Omega.HasType.conv source normal.property.2 (LocalKinding.key_kind omegaKind)
    have lowered := identity_normal ctx well normalKind normal.property.1 sourceNormal
    exact .conv lowered
      (ConversionReflection.reflect_conv normalKind kt normal.property.2.sym) kt
  · exact F1.Embedding.hasType_embed

/-! C071 supplies the reduction equivalence for every finite application tree
whose leaves are identities.  Combining it with the bare-identity theorem
extends exact retyping from one identity to the whole unbounded tree family. -/
theorem closed_tree_iff_in (tree : ComputedInstances.ClosedTree)
    (ctx : F1.FirstContext d) (wf : SubjectPreservation.WellFormed d g)
    (kt : F1.HasKind d t .star) :
    Omega.HasType d g tree.term t ↔ F1.HasType d g tree.term t := by
  have well : WellFormed d g := fun a ha => F1.Embedding.hasKind_embed (wf a ha)
  exact (ComputedInstances.closedTree_iff_identity_omega_in tree well t).trans
    ((identity_iff ctx well kt).trans (ComputedInstances.closedTree_iff_identity_f1_in tree wf t).symm)

theorem closed_tree_iff (tree : ComputedInstances.ClosedTree) (T : Ty)
    (kt : F1.HasKind [] T .star) :
    Omega.HasType [] [] tree.term T ↔ F1.HasType [] [] tree.term T :=
  closed_tree_iff_in tree trivial (by simp [SubjectPreservation.WellFormed]) kt

private abbrev U : Ty := Rigid.unitTy
private abbrev Unary : Kind := .arr .star .star
private abbrev highArg : Ty := .app (.var 0) U
def asymmetricEndpoint : Ty :=
  .all Unary (.arr highArg (.app (.abs .star (.var 0)) highArg))

private theorem u_kind (d : List Kind) : Omega.HasKind d U .star :=
  .all (.arr (.var rfl) (.var rfl))

private theorem highArg_kind : Omega.HasKind [Unary] highArg .star :=
  .app (.var rfl) (u_kind _)

private theorem asymmetric_kind : F1.HasKind [] asymmetricEndpoint .star := by
  apply F1.HasKind.all
  apply F1.HasKind.arr
  · exact .app (.var rfl) (.all (.arr (.var rfl) (.var rfl)))
  · apply F1.HasKind.app (.abs (.var rfl))
    exact .app (.var rfl) (.all (.arr (.var rfl) (.var rfl)))

private theorem asymmetric_source : Omega.HasType [] [] Term.identity asymmetricEndpoint := by
  apply Omega.HasType.gen
  have bkind : Omega.HasKind [Unary]
      (.app (.abs .star (.var 0)) highArg) .star :=
    .app (.abs (.var rfl)) highArg_kind
  have body : Omega.HasType [Unary] [] Term.identity
      (.arr highArg (.app (.abs .star (.var 0)) highArg)) := by
    apply Omega.HasType.lam highArg_kind
    have beta : Omega.Conv (.app (.abs .star (.var 0)) highArg) highArg := .beta
    exact Omega.HasType.conv (.var rfl highArg_kind) beta.sym bkind
  exact body

theorem asymmetric_identity :
    Omega.HasType [] [] Term.identity asymmetricEndpoint ∧
      F1.HasType [] [] Term.identity asymmetricEndpoint := by
  refine ⟨asymmetric_source, ?_⟩
  exact (identity_iff (ctx := (show F1.FirstContext [] from trivial))
      (well := by intro t mem; simp at mem) asymmetric_kind).mp
    asymmetric_source

end FrontierResearch.Lowering.IdentityLookup
