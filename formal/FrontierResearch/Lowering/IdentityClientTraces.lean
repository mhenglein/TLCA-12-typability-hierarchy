import FrontierResearch.Lowering.FiniteIdentity
import FrontierResearch.Lowering.QuantifiedClients

/-! Read the requests to one shared variable from an actual Fω proof.
Its position moves under term binders; its closed declaration stays fixed
under type binders. Every other step can be replayed in F₁. -/
namespace FrontierResearch.Lowering.IdentityClientTraces

open Problem5 Problem5.Omega OmegaTrace OpenObservations

/-- A marked variable may take an unrestricted lookup path to a proper
first-order endpoint. The other six rules record their first-order premises.
The list records one closed request per use, including repeats. -/
inductive Covered : {d : List Kind} → {g : List Ty} → {m : Term} → {t : Ty} →
    Nat → Trace d g m t → List Ty → Prop where
  | use (v : Trace d g (.var i) t) (kt : F1.HasKind d t .star) :
      Covered i v [quantify d t]
  | var (look : g[l]? = some t) (hk : HasKind d t .star)
      (other : l ≠ i) (kt : F1.HasKind d t .star) : Covered i (.var look hk) []
  | lam (hk : HasKind d a .star) (kt : F1.HasKind d a .star) {v : Trace d (a :: g) m b} :
      Covered (i+1) v requests → Covered i (.lam hk v) requests
  | app {f : Trace d g m (.arr a b)} {u : Trace d g n a} :
      Covered i f left → Covered i u right → Covered i (.app f u) (left ++ right)
  | gen [F1.FirstKind k] {g : List Ty} {v : Trace (k :: d) (g.map (Ty.rename Nat.succ)) m b} :
      Covered i v requests → Covered i (.gen v) requests
  | inst {v : Trace d g m (.all k b)} (hk : HasKind d a k) (kt : F1.HasKind d a k) :
      Covered i v requests → Covered i (.inst v hk) requests
  | conv {v : Trace d g m a} (cv : Conv a b) (hk : HasKind d b .star)
      (kt : F1.HasKind d b .star) : Covered i v requests → Covered i (.conv v cv hk) requests

private theorem slot_under {g : List Ty} {i : Nat} (ka : HasKind [] a .star) (slot : g[i]? = some a) :
    (g.map (Ty.rename Nat.succ))[i]? = some a := by
  have h := Finite.map_getElem? (Ty.rename Nat.succ) slot
  rwa [← ConversionNormal.substVarRename, Shared.closed_omega_sub ka] at h

/-- Each recorded request really comes from the original shared declaration.
Closing its local kind context preserves the unrestricted lookup. -/
theorem demands {v : Trace d g m t} (cover : Covered i v requests)
    (ka : HasKind [] a .star) (ctx : F1.FirstContext d) (slot : g[i]? = some a) :
    ∀ r ∈ requests, F1.HasKind [] r .star ∧ HasType [] [a] (.var 0) r := by
  induction cover with
  | use tr kt =>
    intro r hr
    obtain rfl := List.mem_singleton.mp hr
    have lookup := (SharedLookup.slot_iff (ProducersSyntax.omega_closed ka) slot).mp tr.typing
    exact ⟨BinderMaps.quant_kind ctx (by simpa using kt), close_over ka lookup⟩
  | var => simp
  | lam _ _ _ ih => exact ih ctx slot
  | app _ _ l r =>
    intro x mem
    exact (List.mem_append.mp mem).elim (l ctx slot x) (r ctx slot x)
  | gen _ ih => exact ih ⟨inferInstance,ctx⟩ (slot_under ka slot)
  | inst _ _ _ ih => exact ih ctx slot
  | conv _ _ _ _ ih => exact ih ctx slot

private abbrev KeepOthers (i : Nat) (g e : List Ty) :=
  ∀ {j t}, j ≠ i → g[j]? = some t → e[j]? = some t

private theorem keep_cons (others : KeepOthers i g e) : KeepOthers (i+1) (a :: g) (a :: e) := by
  intro j t ne h
  cases j with
  | zero => exact h
  | succ j => exact others (fun eq => ne (congrArg Nat.succ eq)) h

private theorem keep_map (others : KeepOthers i g e) (f : Ty → Ty) :
    KeepOthers i (g.map f) (e.map f) := by
  intro j t ne h
  rw [List.getElem?_map] at h
  obtain ⟨b,hb,rfl⟩ := Option.map_eq_some_iff.mp h
  exact Finite.map_getElem? f (others ne hb)

/-- Replay the original proof at its exact result with one new declaration
at the marked index. All ordinary slots stay available under both binders. -/
theorem replay {v : Trace d g m t} (cover : Covered i v requests)
    (kp : F1.HasKind [] p .star) (ctx : F1.FirstContext d) (slot : e[i]? = some p)
    (others : ∀ {j b}, j ≠ i → g[j]? = some b → e[j]? = some b)
    (calls : ∀ r ∈ requests, F1.HasType [] [p] (.var 0) r) : F1.HasType d e m t := by
  induction cover generalizing e with
  | use tr kt =>
    have openCall := QuantifiedClients.open_at (F1.Embedding.hasKind_embed kp)
      (F1.Embedding.hasType_embed (calls _ (List.mem_cons_self ..)))
    have source := SharedLookup.applyUse (LookupNormalForm.of_hasType openCall rfl rfl)
      (HasType.var slot (ProducersSyntax.omega_closed (F1.Embedding.hasKind_embed kp)))
    exact (ExactLookup.variable_iff ctx slot (Shared.closed_kind kp) kt).mp source
  | var look _ ne kt => exact .var (others ne look) kt
  | lam _ kt _ ih => exact .lam kt (ih ctx slot (keep_cons others) calls)
  | app _ _ left right =>
    exact .app (left ctx slot others (fun r h => calls r (List.mem_append_left _ h)))
      (right ctx slot others (fun r h => calls r (List.mem_append_right _ h)))
  | gen _ ih =>
    exact .gen (ih ⟨inferInstance,ctx⟩ (slot_under (F1.Embedding.hasKind_embed kp) slot)
      (keep_map others _) calls)
  | inst _ kt _ ih => exact .inst (ih ctx slot others calls) kt
  | conv cv _ kt _ ih =>
    have before := ih ctx slot others calls
    exact .conv before (ConversionReflection.reflect_conv (F1.Boundary.typing_is_proper before) kt cv) kt

/-- A closed typing can be used unchanged under additional kind and term assumptions. -/
theorem closed_in (value : F1.HasType [] [] m p) : F1.HasType d g m p := by
  have loose := F1Abstraction.type_subst (e := d) (s := Ty.var) value (by simp)
  have empty : F1.HasType d [] m p := by simpa only [List.map_nil, ConversionCore.tyIdentity] using loose
  have move := SubjectPreservation.typing_rename empty id (g' := g) (by simp)
  simpa only [Subject.rename_id] using move

/-- Any supplier that shares finite observations can be put back into the
original application. Its body provides the observed list through the trace. -/
theorem application_of_family (ka : HasKind [] a .star) (family : FiniteSharing.Serves supplier a)
    (v : Trace d (a :: g) m t) (cover : Covered 0 v requests) (ctx : F1.FirstContext d) :
    ∃ p, F1.HasType [] [] supplier p ∧ F1.HasType d (p :: g) m t ∧
      F1.HasType d g (.app (.lam m) supplier) t := by
  have actual := demands cover ka ctx (by rfl)
  let target (j : Fin requests.length) := requests.get j
  obtain ⟨p,prod,each⟩ := family target
    (fun j => (actual _ (List.get_mem requests j)).1) (fun j => (actual _ (List.get_mem requests j)).2)
  have can (r : Ty) (hr : r ∈ requests) : F1.HasType [] [p] (.var 0) r := by
    obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hr
    exact each j
  have kp := F1.Boundary.typing_is_proper prod
  have body : F1.HasType d (p :: g) m t := replay cover kp ctx rfl (by
    intro j b ne h
    cases j with
    | zero => exact (ne rfl).elim
    | succ j => exact h) can
  exact ⟨p,prod,body,.app (.lam (Shared.closed_kind kp) body) (closed_in prod)⟩

/-- A continuation takes the same locally bound function at two requested types. -/
abbrev twoUseBody := Term.lam (.app (.app (.var 0) (.var 1)) (.var 1))

/-- Construct the source trace and its coverage proof from two actual lookups.
The continuation is the other variable, with type left → right → result. -/
theorem two_uses (ka : HasKind [] a .star)
    (kl : F1.HasKind [] left .star) (kr : F1.HasKind [] right .star)
    (kt : F1.HasKind [] result .star)
    (hl : HasType [] [a] (.var 0) left) (hr : HasType [] [a] (.var 0) right) :
    ∃ v : Trace [] [a] twoUseBody (.arr (.arr left (.arr right result)) result),
      Covered 0 v [left,right] := by
  let continuation := Ty.arr left (.arr right result)
  have kc : F1.HasKind [] continuation .star := .arr kl (.arr kr kt)
  let marked := HasType.var (i := 1) (g := [continuation,a]) rfl ka
  have underBinder {t : Ty} (use : HasType [] [a] (.var 0) t) :=
    SharedLookup.applyUse (LookupNormalForm.of_hasType use rfl rfl) marked
  obtain ⟨l⟩ := OmegaTrace.trace_iff.mpr (underBinder hl)
  obtain ⟨r⟩ := OmegaTrace.trace_iff.mpr (underBinder hr)
  let k := Trace.var (i := 0) (g := [continuation,a]) rfl (F1.Embedding.hasKind_embed kc)
  exact ⟨.lam (F1.Embedding.hasKind_embed kc) (.app (.app k l) r),
    .lam _ kc (.app (.app (.var rfl _ (by decide) kc) (.use l kl)) (.use r kr))⟩

/-- Rebuild the complete unreduced application at its original result. The
finite list of demands is read from its supplied source trace. The same
freshly inferred declaration types the actual supplier and the body. -/
theorem application (tree : ComputedInstances.ClosedTree) (source : HasType [] [] tree.term a)
    (v : Trace d (a :: g) m t) (cover : Covered 0 v requests) (ctx : F1.FirstContext d) :
    ∃ p, F1.HasType [] [] tree.term p ∧ F1.HasType d (p :: g) m t ∧
      F1.HasType d g (.app (.lam m) tree.term) t :=
  application_of_family (LocalKinding.proper source) (fun {_} => FiniteIdentity.tree_family tree source) v cover ctx

end FrontierResearch.Lowering.IdentityClientTraces
