import FrontierResearch.Lowering.BoundHeadSource
import FrontierResearch.Lowering.IdentityClientTraces
import FrontierResearch.Lowering.SharedLookupExamples

/-! Two concrete higher-order sources. One interchanges two live result
variables in two input positions. The other keeps a binary bound head
visible while the callers change its arguments and their result types. -/
namespace FrontierResearch.Lowering.IdentityFamilyExamples

open Problem5 Problem5.Omega ConversionKeys OpenObservations DomainHeads BinderMaps

private abbrev binary := Kind.arr .star (.arr .star .star)
private abbrev high := Kind.arr binary binary
private abbrev fstTy := Ty.abs .star (.abs .star (.var 1))
private abbrev sndTy := Ty.abs .star (.abs .star (.var 0))
private abbrev keep := Ty.abs binary (.var 0)
private abbrev swap := Ty.abs binary (.abs .star (.abs .star (.app (.app (.var 2) (.var 0)) (.var 1))))
private abbrev compute (f g u v : Ty) := Ty.app (.app (.app f g) u) v
private abbrev endo (a : Ty) := Ty.arr a a
private abbrev U := Rigid.unitTy
private abbrev V := endo U

private theorem kU : F1.HasKind d U .star := .all (.arr (.var rfl) (.var rfl))
private theorem kV : F1.HasKind d V .star := .arr kU kU
private theorem kfst : HasKind d fstTy binary := .abs (.abs (.var rfl))
private theorem ksnd : HasKind d sndTy binary := .abs (.abs (.var rfl))
private theorem kkeep : HasKind d keep high := .abs (.var rfl)
private theorem kswap : HasKind d swap high := .abs (.abs (.abs (.app (.app (.var rfl) (.var rfl)) (.var rfl))))

private def pair (l r : Ty) (i : Fin 2) := if i.val = 0 then l else r
private theorem both {P : Ty → Prop} (l : P x) (r : P y) (i : Fin 2) : P (pair x y i) := by
  unfold pair
  split <;> assumption

private abbrev two : List Kind := [.star,.star]
private abbrev xy := endo (.arr (.var 0) (.var 1))
private abbrev yx := endo (.arr (.var 1) (.var 0))
private abbrev values := [compute (.var 2) fstTy (.var 0) (.var 1), compute (.var 2) sndTy (.var 0) (.var 1)]
private abbrev source := quantify [high] (resultBody two two xy values)
private abbrev directL := Ty.arr (quantify two xy) (quantify two xy)
private abbrev directR := Ty.arr (quantify two xy) (quantify two yx)

private theorem kxy : F1.HasKind (two ++ d) xy .star :=
  .arr (.arr (.var rfl) (.var rfl)) (.arr (.var rfl) (.var rfl))
private theorem kyx : F1.HasKind (two ++ d) yx .star :=
  .arr (.arr (.var rfl) (.var rfl)) (.arr (.var rfl) (.var rfl))
private theorem directL_kind : F1.HasKind [] directL .star := .arr (.all (.all kxy)) (.all (.all kxy))
private theorem directR_kind : F1.HasKind [] directR .star := .arr (.all (.all kxy)) (.all (.all kyx))
private theorem values_kind : Arguments (two ++ [high]) two values :=
  .cons (.app (.app (.app (.var rfl) kfst) (.var rfl)) (.var rfl))
    (.cons (.app (.app (.app (.var rfl) ksnd) (.var rfl)) (.var rfl)) .nil)

private theorem supplier : HasType [] [] Term.identity source :=
  .gen (IdentityDirectForm.build (F1.Embedding.hasKind_embed (kxy (d := [high]))) values_kind)

private theorem direct_calls : HasType [] [source] (.var 0) directL ∧ HasType [] [source] (.var 0) directR := by
  have base := HasType.var (i := 0) (g := [source]) rfl (LocalKinding.proper supplier)
  exact ⟨.conv (.inst base kkeep) (passes_conv 5 _) (F1.Embedding.hasKind_embed directL_kind),
    .conv (.inst base kswap) (passes_conv 6 _) (F1.Embedding.hasKind_embed directR_kind)⟩

/-- Both live result variables occur together. Swapping the two inputs
changes the result, and neither demand serves its peer even in Fω. -/
theorem two_by_two : HasType [] [] Term.identity source ∧
    HasType [] [source] (.var 0) directL ∧ HasType [] [source] (.var 0) directR ∧
    F1.HasType [] [] Term.identity (quantify two xy) ∧
    (¬ HasType [] [directL] (.var 0) directR) ∧ (¬ HasType [] [directR] (.var 0) directL) := by
  have different : ¬ Conv directL directR := fun c => (by decide : directL ≠ directR)
    (ObserverPairs.same_normal ((isNormal_iff _).1 (by decide)) ((isNormal_iff _).1 (by decide)) c)
  exact ⟨supplier,direct_calls.1,direct_calls.2,.gen (.gen (.lam (.arr (.var rfl) (.var rfl))
    (.var rfl (.arr (.var rfl) (.var rfl))))), fun h => different (SharedLookupExamples.arrow_lookup h),
    fun h => different (SharedLookupExamples.arrow_lookup h).sym⟩

private abbrev headed (x y : Ty) := Ty.app (.app (.var 0) x) y
private abbrev highBody := headed (compute (.var 1) fstTy U V) (compute (.var 1) sndTy U V)
private abbrev headSource := quantify [high,.star] (.arr (.all binary highBody) (.var 1))
private abbrev requestX := Ty.all .star (.arr (.all binary (headed U V)) (.var 0))
private abbrev requestV := Ty.arr (.all binary (headed V U)) V

private theorem applied_kind (g : HasKind [binary,high,.star] u binary) :
    HasKind [binary,high,.star] (compute (.var 1) u U V) .star :=
  .app (.app (.app (.var rfl) g) (F1.Embedding.hasKind_embed kU)) (F1.Embedding.hasKind_embed kV)
private theorem headed_kind : HasKind [binary,high,.star] highBody .star :=
  .app (.app (.var rfl) (applied_kind kfst)) (applied_kind ksnd)
private theorem bound : BoundHead [binary] [high,.star] highBody :=
  ⟨0,binary,by decide,.applied (.applied (.var rfl) (applied_kind kfst)) (applied_kind ksnd)⟩

private theorem head_supplier : HasType [] [] Term.identity headSource := by
  apply HasType.gen
  apply HasType.gen
  apply HasType.lam (.all headed_kind)
  exact supply_any (ks := [binary]) (b := highBody) (HasType.var (i := 0) rfl (.all headed_kind)) bound (.var rfl)

private theorem kX : F1.HasKind [] requestX .star := .all (.arr (.all (.app (.app (.var rfl) kU) kV)) (.var rfl))
private theorem kXV : F1.HasKind [.star] (.arr (.all binary (headed U V)) (.var 0)) .star :=
  .arr (.all (.app (.app (.var rfl) kU) kV)) (.var rfl)
private theorem kRV : F1.HasKind [] requestV .star := .arr (.all (.app (.app (.var rfl) kV) kU)) kV

private theorem head_calls : HasType [] [headSource] (.var 0) requestX ∧ HasType [] [headSource] (.var 0) requestV := by
  have base := HasType.var (i := 0) (g := [headSource]) rfl (LocalKinding.proper head_supplier)
  have openBase := HasType.var (i := 0) (d := [.star]) (g := [headSource]) rfl
    (ProducersSyntax.omega_closed (LocalKinding.proper head_supplier))
  refine ⟨.gen ?_, .conv (.inst (.inst base (F1.Embedding.hasKind_embed kV)) kswap) (passes_conv 6 _)
    (F1.Embedding.hasKind_embed kRV)⟩
  exact .conv (.inst (.inst openBase (HasKind.var (i := 0) rfl)) kkeep) (passes_conv 5 _)
    (F1.Embedding.hasKind_embed kXV)

/-- The first request retains a fresh result variable. The second returns a
closed proper type and reverses the two arguments to the bound binary head. -/
theorem bound_binary : HasType [] [] Term.identity headSource ∧
    HasType [] [headSource] (.var 0) requestX ∧ HasType [] [headSource] (.var 0) requestV ∧
    (¬ Conv requestX requestV) ∧ ∃ p, F1.HasType [] [] Term.identity p ∧
      F1.HasType [] [p] (.var 0) requestX ∧ F1.HasType [] [p] (.var 0) requestV := by
  obtain ⟨p,prod,calls⟩ := BoundHeadSource.family (a := headSource) (LocalKinding.proper head_supplier)
    (outer := [high,.star]) (.refl) bound (pair requestX requestV)
    (both (P := fun t => F1.HasKind [] t .star) kX kRV)
    (both (P := fun t => HasType [] [headSource] (.var 0) t) head_calls.1 head_calls.2)
  exact ⟨head_supplier,head_calls.1,head_calls.2,fun eq => NormalInversion.arrow_not_all eq.sym,
    p,prod,calls 0,calls 1⟩

/-- The complete family theorem derives one declaration from the two actual
lookups in two_by_two. Its two closed endpoints are incomparable. -/
theorem shared_two_by_two : ∃ p, F1.HasType [] [] Term.identity p ∧
    F1.HasType [] [p] (.var 0) directL ∧ F1.HasType [] [p] (.var 0) directR := by
  obtain ⟨p,prod,calls⟩ := FiniteIdentity.all_finite supplier (pair directL directR)
    (both (P := fun t => F1.HasKind [] t .star) directL_kind directR_kind)
    (both (P := fun t => HasType [] [source] (.var 0) t) direct_calls.1 direct_calls.2)
  exact ⟨p,prod,calls 0,calls 1⟩

private abbrev continuation := Ty.arr directL (.arr directR V)
private abbrev client := Term.lam (.app (.app (.var 0) (.var 1)) (.var 1))
private abbrev tree := ComputedInstances.ClosedTree.app .identity .identity

/-- The term is (λf.λk.k f f) (I I). It retains both applications of k
and the supplier redex, and it handles two incomparable demands from one f. -/
theorem whole_program :
    ∃ p, F1.HasType [] [] tree.term p ∧ F1.HasType [] [p] client (.arr continuation V) ∧
      F1.HasType [] [] (.app (.lam client) tree.term) (.arr continuation V) := by
  have kc : F1.HasKind [] continuation .star := .arr directL_kind (.arr directR_kind kV)
  let provider := HasType.var (i := 1) (g := [continuation,source]) rfl (LocalKinding.proper supplier)
  have make (t : Ty) (use : HasType [] [source] (.var 0) t) :=
    SharedLookup.applyUse (LookupNormalForm.of_hasType use rfl rfl) provider
  obtain ⟨l⟩ := OmegaTrace.trace_iff.mpr (make directL direct_calls.1)
  obtain ⟨r⟩ := OmegaTrace.trace_iff.mpr (make directR direct_calls.2)
  let k := OmegaTrace.Trace.var (i := 0) (g := [continuation,source]) rfl (F1.Embedding.hasKind_embed kc)
  let body := OmegaTrace.Trace.lam (F1.Embedding.hasKind_embed kc) (.app (.app k l) r)
  have covered : IdentityClientTraces.Covered 0 body [directL,directR] := by
    exact .lam _ kc (.app (.app (.var rfl _ (by decide) kc) (.use l directL_kind)) (.use r directR_kind))
  exact IdentityClientTraces.application tree ((ComputedInstances.closedTree_iff_identity_omega tree source).mpr supplier)
    body covered trivial

/-- A marked lookup may end below a live type generalization. The result
quantifies that variable again in the unreduced application (λf.f) I. -/
theorem live_type_binder :
    ∃ p, F1.HasType [] [] Term.identity p ∧ F1.HasType [] [p] (.var 0) requestX ∧
      F1.HasType [] [] (.app (.lam (.var 0)) Term.identity) requestX := by
  have base := HasType.var (i := 0) (d := [.star]) (g := [headSource]) rfl
    (ProducersSyntax.omega_closed (LocalKinding.proper head_supplier))
  have observed := HasType.conv (.inst (.inst base (HasKind.var (i := 0) rfl)) kkeep)
    (passes_conv 5 _) (F1.Embedding.hasKind_embed kXV)
  obtain ⟨tr⟩ := OmegaTrace.trace_iff.mpr observed
  let body : OmegaTrace.Trace [] [headSource] (.var 0) requestX := .gen tr
  have cover : IdentityClientTraces.Covered 0 body [requestX] := .gen (.use tr kXV)
  exact IdentityClientTraces.application .identity head_supplier body cover trivial

/-- A higher-order binder that remains visible inside an arrow domain
precludes every first-order request. The empty-family result still applies. -/
theorem high_inner_boundary :
    let D := Ty.all high U
    HasType [] [] Term.identity (.arr D D) ∧
    (∀ t, F1.HasKind [] t .star → ¬ HasType [] [.arr D D] (.var 0) t) ∧
    ∃ p, F1.HasType [] [] Term.identity p ∧ ∀ _i : Fin 0, F1.HasType [] [p] (.var 0) U := by
  dsimp only
  have kD : HasKind [] (.all high U) .star := .all (F1.Embedding.hasKind_embed kU)
  have src := HasType.lam (g := []) kD (HasType.var (i := 0) rfl kD)
  refine ⟨src,?_,FiniteIdentity.all_finite src (fun _ : Fin 0 => U) (fun _ => kU) (fun i => i.elim0)⟩
  intro t kt lookup
  obtain ⟨ds,xs,dom,cod,_,args,kd,_,cv,_,_⟩ := ArrowRequests.extract (LocalKinding.proper src)
    (outer := []) (domain := .all high U) (result := .all high U) .refl lookup kt
  cases args
  have visible : Conv (quantify [high] U) dom := by
    simpa only [quantify,FiniteClients.prefixSub,ConversionCore.tyIdentity] using cv
  have invalid := (ArrowRequests.first_prefix kd visible).1.1.ok
  simp [F1.firstKind] at invalid

end FrontierResearch.Lowering.IdentityFamilyExamples
