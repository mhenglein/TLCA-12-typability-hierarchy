import FrontierResearch.Lowering.ProjectionForm
import FrontierResearch.Lowering.IdentityDomainClass
import FrontierResearch.Lowering.IdentityDomainPrefix
import FrontierResearch.Lowering.NormalInversion

/-! Source inversion for the first projection `λx.λy.x`.

The source declaration is normalized before either term lambda is inverted.
The first arrow contributes the retained argument, while the second arrow
contributes a discarded domain.  Quantifiers between the two arrows are
opened in the term typing and then closed again in the returned shape.
-/
namespace FrontierResearch.Lowering.ProjectionSource

open Problem5 Problem5.Omega
open ConversionCore ConversionNormal ConversionKeys LocalKinding
open FiniteClients OpenObservations DomainHeads BinderMaps
open IdentityDomain IdentityDomainClass IdentityDomainPrefix
open NormalInversion LookupHeads LookupNormalForm

private abbrev WellFormed (d : List Kind) (g : List Ty) :=
  ∀ t ∈ g, Omega.HasKind d t .star

private abbrev Align (g G : List Ty) :=
  ∀ {i : Nat} {t : Ty}, g[i]? = some t →
    ∃ u, G[i]? = some u ∧ Omega.Conv t u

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
  | app hf hu ihf ihu => exact .app (ihf align well) (ihu align well)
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

private theorem first_body_at
    (source : Omega.HasType d g Term.kestrel (.arr a b))
    (well : WellFormed d g) (ka : Omega.HasKind d a .star)
    (kb : Omega.HasKind d b .star) :
    Omega.HasType d (a :: g) (.lam (.var 1)) b := by
  obtain ⟨x, y, body, cx, cy⟩ := NormalInversion.arrow_lambda source
  have moved := transport body (align_head cx) (well_head ka well)
  exact .conv moved cy kb

private theorem second_body_at
    (source : Omega.HasType d [p] (.lam (.var 1)) (.arr a b))
    (well : Omega.HasKind d p .star) (ka : Omega.HasKind d a .star)
    (kb : Omega.HasKind d b .star) :
    Omega.HasType d [a, p] (.var 1) b := by
  obtain ⟨x, y, body, cx, cy⟩ := NormalInversion.arrow_lambda source
  have moved := transport body (align_head cx) (well_head ka (by
    intro t mem
    rcases List.mem_singleton.mp mem with rfl
    exact well))
  exact .conv moved cy kb

private theorem liftRenN_add (n r s i : Nat) :
    BinderMaps.liftRenN n (fun j => r + j)
        (BinderMaps.liftRenN n (fun j => s + j) i) =
      BinderMaps.liftRenN n (fun j => r + s + j) i := by
  induction n generalizing i with
  | zero =>
      simp only [BinderMaps.liftRenN]
      omega
  | succ n ih =>
      cases i with
      | zero => rfl
      | succ i =>
          simp only [BinderMaps.liftRenN, upRen]
          exact congrArg Nat.succ (ih (i := i))

private theorem shiftPast_join (as rs ms : List Kind) (b : Ty) :
    shiftPast as rs (shiftPast as ms b) = shiftPast as (rs ++ ms) b := by
  unfold shiftPast
  rw [tyRR]
  congr 1
  funext i
  simpa [List.length_append] using liftRenN_add as.length rs.length ms.length i

private theorem args_length_eq (args : Arguments d ks xs) :
    xs.length = ks.length := by
  induction args with
  | nil => rfl
  | cons _ _ ih => simp [ih]

private theorem prefix_tail (xs : List Ty) (i : Nat) :
    prefixSub xs (xs.length + i) = .var i := by
  induction xs with
  | nil => simp [prefixSub]
  | cons _ xs ih => simpa [prefixSub, Nat.succ_add] using ih

private theorem stable_terminal (normal : BetaNormal b)
    (kb : HasKind (ks ++ d) b .star)
    (core : ∀ k u, b ≠ .all k u) (rigid : ¬ BoundHead ks d b)
    (args : Arguments d ks xs) :
    ∀ q u, ¬ Conv (b.subst (prefixSub xs)) (.all q u) := by
  intro q u cv
  rcases omega_proper_cases normal kb with
    ⟨k, body, eq⟩ | ⟨a, c, rfl⟩ | ⟨i, h, sp⟩
  · exact core k body eq
  · exact NormalInversion.arrow_not_all cv
  · have outside : ks.length ≤ i :=
      Nat.le_of_not_gt (fun hi => rigid ⟨i, h, hi, sp⟩)
    have pos : xs.length + (i - ks.length) = i := by
      rw [args_length_eq args]
      omega
    exact sp.sub_variable_not_all _ (pos ▸ prefix_tail xs (i - ks.length)) cv

private theorem elimination_terminal (normal : BetaNormal b)
    (kb : HasKind (ks ++ d) b .star)
    (core : ∀ k u, b ≠ .all k u) (rigid : ¬ BoundHead ks d b)
    (decl : Conv (quantify ks b) a) (h : LookupNormalForm.Elim d a t) :
    ∃ keep done xs, ks = keep ++ done ∧ Arguments d done xs ∧
      Conv ((quantify keep b).subst (prefixSub xs)) t := by
  induction h with
  | base =>
      exact ⟨ks, [], [], (List.append_nil _).symm, .nil, by
        change Conv ((quantify ks b).subst Ty.var) a
        rw [tyIdentity]
        exact decl⟩
  | conv _ eq _ ih =>
      obtain ⟨keep, tail, xs, same, args, prior⟩ := ih
      exact ⟨keep, tail, xs, same, args, prior.trans eq⟩
  | @inst q body x _ kx ih =>
      obtain ⟨keep, tail, xs, same, args, prior⟩ := ih
      rcases keep.eq_nil_or_concat with rfl | ⟨rest, k, last⟩
      · have done_eq : ks = tail := by simpa using same
        subst tail
        exact (stable_terminal normal kb core rigid args _ _ prior).elim
      · rw [last, List.concat_eq_append, IdentityDomainClass.quantify_append] at prior
        obtain ⟨rfl, parts⟩ := NormalInversion.all_parts prior
        refine ⟨rest, k :: tail, x :: xs, ?_, .cons kx args, ?_⟩
        · simpa [last, List.concat_eq_append, List.append_assoc] using same
        · rw [← instantiate_prefix]
          exact Rigid.raw_sub parts (oneSub x)

private theorem terminal_direct {d : List Kind} {ks : List Kind} {b a t : Ty}
    {g : List Ty} {i : Nat}
    (normal : BetaNormal b) (kb : HasKind (ks ++ d) b .star)
    (core : ∀ k u, b ≠ .all k u) (rigid : ¬ BoundHead ks d b)
    (decl : Conv (quantify ks b) a)
    (look : HasType d g (.var i) t) (slot : g[i]? = some a)
    (terminal : ∀ q u, ¬ Conv (.all q u) t) :
    ∃ xs, Arguments d ks xs ∧ Conv (b.subst (prefixSub xs)) t := by
  cases LookupNormalForm.of_hasType look rfl slot with
  | gen _ eq _ => exact (terminal _ _ eq).elim
  | elim e =>
      obtain ⟨keep, done, xs, same, args, cv⟩ :=
        elimination_terminal normal kb core rigid decl e
      rcases keep.eq_nil_or_concat with rfl | ⟨rest, k, last⟩
      · have eq : ks = done := by simpa using same
        exact ⟨xs, eq ▸ args, cv⟩
      · rw [last, List.concat_eq_append, IdentityDomainClass.quantify_append] at cv
        exact (terminal k _ cv).elim

private theorem renamed_terminal (nb : BetaNormal b)
    (stop : NoUniversal b) (r : Nat → Nat) :
    NoUniversal (b.rename r) := by
  intro q u cv
  obtain ⟨z, left, right⟩ := convJoin cv
  obtain rfl := normalStarEq (normalRename nb r) left
  obtain ⟨c, shape, _⟩ := TraceLowering.star_all right
  cases b with
  | all k t => exact stop k t .refl
  | var | arr | app | abs => cases shape

theorem from_kestrel (src : HasType [] [] Term.kestrel a) :
    ∃ outer as ms rs b e vs,
      HasKind (as ++ outer) b .star ∧
      HasKind (ms ++ outer) e .star ∧
      Arguments ((rs ++ ms) ++ outer) as vs ∧
      Conv a (quantify outer (ProjectionForm.body as ms rs b e vs)) := by
  let ka := LocalKinding.proper src
  let nf := key ka
  have kn := LocalKinding.key_kind ka
  obtain ⟨outer, core, shape, kc, nc, stop⟩ :=
    IdentityDomainClass.strip kn nf.property.1
  simp only [List.append_nil] at kc
  have opened := open_prefix (shape ▸ HasType.conv src nf.property.2 kn)
  rcases NormalInversion.lambda_normal_shape opened nc with
    ⟨dom, res, rfl⟩ | ⟨q, u, rfl⟩
  · cases nc with
    | arr nd nr =>
      have first := first_body_at opened (by intro t mem; simp at mem)
        (LocalTrace.left kc)
        (LocalTrace.right kc)
      obtain ⟨as, b, eqd, kb, nb, terminalB⟩ :=
        IdentityDomainClass.strip (LocalTrace.left kc) nd
      obtain ⟨ms, mid, eqm, km, nm, terminalM⟩ :=
        IdentityDomainClass.strip (LocalTrace.right kc) nr
      subst dom
      subst res
      have middle := IdentityDomainPrefix.open_under (qs := ms) first
      change HasType (ms ++ outer) [renameDepth ms.length (quantify as b)]
        (.lam (.var 1)) mid at middle
      rcases NormalInversion.lambda_normal_shape middle nm with
        ⟨e, r, rfl⟩ | ⟨q, u, rfl⟩
      · cases nm with
        | arr ne nr =>
          have kdom : HasKind (ms ++ outer)
              (renameDepth ms.length (quantify as b)) .star := by
            rw [shifted_quantify]
            exact quant_omega (shiftPast_omega (rs := ms) kb)
          have second := second_body_at middle kdom
            (LocalTrace.left km) (LocalTrace.right km)
          obtain ⟨rs, rbody, eqr, kr, nrbody, terminalR⟩ :=
            IdentityDomainClass.strip (LocalTrace.right km) nr
          subst r
          have under := IdentityDomainPrefix.open_under (qs := rs) second
          have shiftedKind : HasKind (as ++ ((rs ++ ms) ++ outer))
              (shiftPast as (rs ++ ms) b) .star :=
            shiftPast_omega (rs := rs ++ ms) kb
          have shiftedDecl :
              renameDepth rs.length (renameDepth ms.length (quantify as b)) =
                quantify as (shiftPast as (rs ++ ms) b) := by
            rw [shifted_quantify, shifted_quantify, shiftPast_join]
          have shiftedNormal :
              BetaNormal (shiftPast as (rs ++ ms) b) := by
            simpa [shiftPast] using normalRename nb _
          have shiftedTerminal :
              NoUniversal (shiftPast as (rs ++ ms) b) := by
            simpa [shiftPast] using renamed_terminal nb terminalB _
          have under' : HasType ((rs ++ ms) ++ outer)
              [renameDepth rs.length e,
                renameDepth rs.length (renameDepth ms.length (quantify as b))]
              (.var 1) rbody := by
            simpa only [List.map_cons, List.map_nil, List.append_assoc] using under
          have requested : HasKind ((rs ++ ms) ++ outer) rbody .star := by
            simpa [List.append_assoc] using kr
          have shiftedNoAll :
              ∀ q u, shiftPast as (rs ++ ms) b ≠ .all q u := by
            intro q u eq
            exact shiftedTerminal q u (eq ▸ .refl)
          have shiftedDeclConv :
              Conv (quantify as (shiftPast as (rs ++ ms) b))
                (renameDepth rs.length (renameDepth ms.length (quantify as b))) := by
            rw [shiftedDecl]
            exact .refl
          have targetNoAll : ∀ q u, ¬ Conv (.all q u) rbody := by
            intro q u cv
            exact terminalR q u cv.sym
          by_cases head :
              BoundHead as ((rs ++ ms) ++ outer)
                (shiftPast as (rs ++ ms) b)
          · obtain ⟨vs, args, matchResult⟩ :=
              TerminalInputs.bound_realizes head requested
            refine ⟨outer, as, ms, rs, b, e, vs, kb,
              LocalTrace.left km, args, nf.property.2.trans ?_⟩
            rw [shape]
            exact quantify_conv outer (.arr .refl
              (quantify_conv ms (.arr .refl
                (quantify_conv rs matchResult.sym))))
          · obtain ⟨vs, args, matchResult⟩ := terminal_direct
              shiftedNormal shiftedKind shiftedNoAll head
              shiftedDeclConv under' (by rfl) targetNoAll
            refine ⟨outer, as, ms, rs, b, e, vs, kb,
              LocalTrace.left km, args, nf.property.2.trans ?_⟩
            rw [shape]
            exact quantify_conv outer (.arr .refl
              (quantify_conv ms (.arr .refl
                (quantify_conv rs matchResult.sym))))
      · exact (terminalM q u .refl).elim
  · exact (stop q u .refl).elim

/-! The recorded shape is also sufficient.  We first type the retained
variable after all result binders have been opened, then close those binders,
the discarded-domain binders, and finally the outer kind prefix. -/
theorem build (kb : HasKind (as ++ outer) b .star)
    (ke : HasKind (ms ++ outer) e .star)
    (args : Arguments ((rs ++ ms) ++ outer) as vs) :
    HasType outer [] Term.kestrel
      (ProjectionForm.body as ms rs b e vs) := by
  have kdom : HasKind outer (quantify as b) .star := quant_omega kb
  have shiftedKind : HasKind (as ++ ((rs ++ ms) ++ outer))
      (shiftPast as (rs ++ ms) b) .star :=
    shiftPast_omega (rs := rs ++ ms) kb
  have shiftedDecl :
      renameDepth rs.length (renameDepth ms.length (quantify as b)) =
        quantify as (shiftPast as (rs ++ ms) b) := by
    rw [shifted_quantify, shifted_quantify, shiftPast_join]
  have xbase : HasType ((rs ++ ms) ++ outer)
      [renameDepth rs.length e,
        quantify as (shiftPast as (rs ++ ms) b)]
      (.var 1) (quantify as (shiftPast as (rs ++ ms) b)) := by
    exact Omega.HasType.var (by simp) (quant_omega shiftedKind)
  have xused := args.apply xbase
  have xused' : HasType ((rs ++ ms) ++ outer)
      [renameDepth rs.length e,
        renameDepth rs.length (renameDepth ms.length (quantify as b))]
      (.var 1) ((shiftPast as (rs ++ ms) b).subst (prefixSub vs)) := by
    simpa [shiftedDecl] using xused
  have xclosed : HasType (ms ++ outer)
      [e, renameDepth ms.length (quantify as b)]
      (.var 1) (quantify rs ((shiftPast as (rs ++ ms) b).subst (prefixSub vs))) := by
    apply IdentityDomain.generalize_prefix_omega (qs := rs)
    simpa [List.map_cons, List.map_nil] using xused'
  have inner : HasType (ms ++ outer) [renameDepth ms.length (quantify as b)]
      (.lam (.var 1))
      (.arr e (quantify rs ((shiftPast as (rs ++ ms) b).subst (prefixSub vs)))) := by
    exact .lam ke xclosed
  have inner_closed : HasType outer [quantify as b]
      (.lam (.var 1))
      (quantify ms (.arr e (quantify rs
        ((shiftPast as (rs ++ ms) b).subst (prefixSub vs))))) := by
    apply IdentityDomain.generalize_prefix_omega (qs := ms)
    simpa [List.map_cons, List.map_nil] using inner
  have result : HasType outer [] Term.kestrel
      (.arr (quantify as b)
        (quantify ms (.arr e (quantify rs
          ((shiftPast as (rs ++ ms) b).subst (prefixSub vs)))))) := by
    exact .lam kdom inner_closed
  simpa [ProjectionForm.body] using result

/-! Exact source characterization for the first projection. -/
theorem declaration_iff (ka : HasKind [] a .star) :
    HasType [] [] Term.kestrel a ↔
      ∃ outer as ms rs b e vs,
        HasKind (as ++ outer) b .star ∧
        HasKind (ms ++ outer) e .star ∧
        Arguments ((rs ++ ms) ++ outer) as vs ∧
        Conv a (quantify outer (ProjectionForm.body as ms rs b e vs)) := by
  refine ⟨from_kestrel, ?_⟩
  rintro ⟨outer, as, ms, rs, b, e, vs, kb, ke, args, cv⟩
  apply HasType.conv _ cv.sym ka
  apply IdentityDomain.generalize_prefix_omega (qs := outer) (d := []) (g := [])
  simpa using build kb ke args

end FrontierResearch.Lowering.ProjectionSource
