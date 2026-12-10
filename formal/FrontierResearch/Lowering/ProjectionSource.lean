import FrontierResearch.Lowering.ProjectionForm
import FrontierResearch.Lowering.IdentityDomainClass
import FrontierResearch.Lowering.IdentityDomainPrefix
import FrontierResearch.Lowering.IdentityLookup
import FrontierResearch.Lowering.NormalInversion
import FrontierResearch.Lowering.SharedLookup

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
open IdentityDomain IdentityDomainClass IdentityDomainPrefix IdentityLookup SharedLookup
open NormalInversion LookupHeads LookupNormalForm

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
      have first := IdentityLookup.body_at_arrow opened
        (by intro t mem; simp at mem)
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
          have second := IdentityLookup.body_at_arrow middle
            (by
              intro t mem
              rcases List.mem_singleton.mp mem with rfl
              exact kdom)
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
          have targetNoAll : NoUniversal rbody := terminalR
          have actualKind : HasKind ((rs ++ ms) ++ outer)
              (renameDepth rs.length (renameDepth ms.length (quantify as b))) .star := by
            rw [shiftedDecl]
            exact quant_omega shiftedKind
          have singleton := (SharedLookup.slot_iff actualKind (by rfl)).mp under'
          obtain ⟨vs, args, matchResult⟩ :=
            (TerminalInputs.terminal_iff actualKind shiftedDeclConv.sym
              shiftedKind shiftedNormal shiftedTerminal requested targetNoAll).mp singleton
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
