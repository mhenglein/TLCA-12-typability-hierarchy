import FrontierResearch.Lowering.QuantifiedDomain
import FrontierResearch.Lowering.ObservationBody

/-! A finite family of arbitrary closed lookup results can have different
outer quantifiers. Open each result at fresh constructor variables. The
final declaration quantifies over all these variables and one selector. -/
namespace FrontierResearch.Lowering.QuantifiedClients

open Problem5 Problem5.Omega ConversionCore ConversionNormal ConversionKeys
open OpenObservations QuantifiedDomain GenericInterfaceSelectors FiniteClients

private theorem closed_shift (ka : HasKind [] a k) : a.rename Nat.succ = a := by
  rw [← substVarRename, Shared.closed_omega_sub ka]

theorem open_at (ka : HasKind [] a .star)
    (h : HasType [] [a] (.var 0) (quantify ks t)) : HasType ks [a] (.var 0) t := by
  induction ks generalizing t with
  | nil => exact h
  | cons k ks ih =>
    have w := PointwiseSource.under_binder (ih (t := .all k t) h) k
    have inst := HasType.inst w (HasKind.var (i := 0) (d := k :: ks) rfl)
    simpa only [List.map_cons, List.map_nil, closed_shift ka, PointwiseCarrier.instantiate_fresh] using inst

private theorem first_peel (kt : F1.HasKind d t .star) (ctx : F1.FirstContext d) :
    F1.FirstContext (ObservationBody.peel d t).1 ∧
      F1.HasKind (ObservationBody.peel d t).1 (ObservationBody.peel d t).2 .star ∧
      ∀ k b, (ObservationBody.peel d t).2 ≠ .all k b := by
  induction t generalizing d with
  | all k b ih =>
    cases kt with | all hb => exact ih hb ⟨inferInstance, ctx⟩
  | var | arr | abs | app => exact ⟨ctx, kt, by intros k b h; cases h⟩

/-- Normalize a closed demand, open its quantifiers at fresh variables,
and preserve its original declaration and the exact conversion back. -/
theorem open_request (ka : HasKind [] a .star) (kt : F1.HasKind [] t .star)
    (use : HasType [] [a] (.var 0) t) :
    ∃ ds c, F1.FirstContext ds ∧ F1.HasKind ds c .star ∧
      (∀ q u, ¬ Conv (.all q u) c) ∧ HasType ds [a] (.var 0) c ∧ Conv (quantify ds c) t := by
  let nt := key (F1.Embedding.hasKind_embed kt)
  have info := ObservationBody.peel_spec (LocalKinding.key_kind (F1.Embedding.hasKind_embed kt)) nt.property.1
  have low := first_peel (F1.conv_wellKinded (ConversionReflection.key_in_f1 kt)).2 trivial
  let ds := (ObservationBody.peel [] nt.val).1
  let core := (ObservationBody.peel [] nt.val).2
  have typ := HasType.conv use nt.property.2 (LocalKinding.key_kind (F1.Embedding.hasKind_embed kt))
  have opened : HasType ds [a] (.var 0) core := by
    apply open_at ka
    rw [info.2.2]
    exact typ
  have noAll (q : Kind) (u : Ty) (cv : Conv (.all q u) core) : False := by
    obtain ⟨w, left, right⟩ := convJoin cv
    obtain rfl := normalStarEq info.2.1 right
    obtain ⟨u', eq, _⟩ := TraceLowering.star_all left
    exact low.2.2 q u' eq
  exact ⟨ds, core, low.1, low.2.1, noAll, opened, info.2.2.symm ▸ nt.property.2.sym⟩

/-- Each closed client determines a finite prefix and a first-order template. -/
theorem extract [F1.FirstKind k] (hv : F1.HasKind [] v k) (kt : F1.HasKind [] t .star)
    (use : HasType [] [highSource k v] (.var 0) t) :
    ∃ ds b, F1.FirstContext ds ∧ F1.HasKind (k :: ds) b .star ∧
      Conv (quantify ds (requestType k b v)) t := by
  obtain ⟨ds, _, ctx, kc, noAll, opened, back⟩ := open_request
    (LocalKinding.proper (high_identity (F1.Embedding.hasKind_embed hv))) kt use
  obtain ⟨b, kb, cv⟩ := extract_row hv kc noAll opened
  exact ⟨ds, b, ctx, kb, (quantify_conv ds cv).trans back⟩

private theorem first_append (a : F1.FirstContext ds) (b : F1.FirstContext es) :
    F1.FirstContext (ds ++ es) := by
  induction ds with
  | nil => exact b
  | cons _ _ ih => exact ⟨a.1, ih a.2⟩

/-- Put each of a finite number of lists into its own consecutive block. -/
private theorem common_context (ds : Fin n → List Kind) (first : ∀ i, F1.FirstContext (ds i)) :
    ∃ big, F1.FirstContext big ∧ ∀ i, ∃ l r, big = l ++ ds i ++ r := by
  induction n with
  | zero => exact ⟨[], trivial, fun i => i.elim0⟩
  | succ n ih =>
    obtain ⟨big, ctx, block⟩ := ih (fun i => ds i.succ) (fun i => first i.succ)
    refine ⟨ds 0 ++ big, first_append (first 0) ctx, ?_⟩
    intro i
    refine Fin.cases ⟨[], big, rfl⟩ (fun j => ?_) i
    obtain ⟨l, r, eq⟩ := block j
    exact ⟨ds 0 ++ l, r, by simp [eq, List.append_assoc]⟩

private theorem kind_tail {d : List Kind} {r : Nat → Nat}
    (map : ∀ i q, d[i]? = some q → e[r i]? = some q) (hb : F1.HasKind (k :: d) b .star) :
    F1.HasKind (k :: e) (b.rename (upRen r)) .star := by
  apply F1.Boundary.kind_rename hb
  intro i q look
  cases i with
  | zero => exact look
  | succ j => exact map j q look

private theorem block_lookup (l d r : List Kind) (i : Nat) (look : d[i]? = some q) :
    (l ++ d ++ r)[l.length + i]? = some q := by
  have lt := List.getElem?_eq_some_iff.mp look |>.1
  simpa [List.getElem?_append, lt, Nat.add_comm l.length i] using look

private abbrev U := Rigid.unitTy

/-- Unused blocks receive a closed first-order constant of the recorded kind. -/
private def retract (big : List Kind) (offset width j : Nat) : Ty :=
  if offset ≤ j ∧ j < offset + width then .var (j - offset)
  else LookupHeads.firstConstant (big[j]?.getD .star) U

private theorem retract_kind {big l ds r : List Kind} (block : big = l ++ ds ++ r)
    (j : Nat) (look : big[j]? = some q) (hq : F1.FirstKind q) :
    F1.HasKind ds (retract big l.length ds.length j) q := by
  unfold retract
  split
  next inBlock =>
    apply F1.HasKind.var
    subst big
    have lt : j < (l ++ ds).length := by simpa using inBlock.2
    have mid : j - l.length < ds.length := by omega
    simpa [List.getElem?_append, lt, Nat.not_lt.mpr inBlock.1, mid] using look
  next => rw [look]; exact LookupHeads.firstConstant_kind (.all (.arr (.var rfl) (.var rfl))) hq

/-- Embedding a client context into the shared prefix, and the substitution
which restores its variables when this client is selected. -/
structure ContextBlock (d big : List Kind) where
  index : Nat → Nat
  value : Nat → Ty
  index_kind : ∀ i q, d[i]? = some q → big[index i]? = some q
  value_kind : ∀ j q, big[j]? = some q → F1.FirstKind q → F1.HasKind d (value j) q
  restore : ∀ i q, d[i]? = some q → value (index i) = .var i

/-- The same prefix can store every context in a finite family. The other
clients' variables receive closed constants of their required kinds. -/
theorem common_blocks (ds : Fin n → List Kind) (first : ∀ i, F1.FirstContext (ds i)) :
    ∃ big, F1.FirstContext big ∧ ∀ i, Nonempty (ContextBlock (ds i) big) := by
  obtain ⟨big, ctx, blocks⟩ := common_context ds first
  refine ⟨big, ctx, ?_⟩
  intro i
  obtain ⟨l, r, eq⟩ := blocks i
  refine ⟨⟨fun j => l.length + j, retract big l.length (ds i).length,
    fun j q h => eq ▸ block_lookup l (ds i) r j h,
    fun j _ look hq => retract_kind eq j look hq, ?_⟩⟩
  intro j q look
  have lt := List.getElem?_eq_some_iff.mp look |>.1
  simp [retract, lt]

/-- Instantiate an arbitrary kinded prefix with values in the client's context. -/
theorem specialize_prefix (first : F1.FirstContext ks) (kt : F1.HasKind ks t .star) (s : Nat → Ty)
    (values : ∀ i k, ks[i]? = some k → F1.FirstKind k → F1.HasKind d (s i) k)
    (h : F1.HasType d g m (quantify ks t)) : F1.HasType d g m (t.subst s) := by
  induction ks generalizing t s with
  | nil => simpa only [quantify, Shared.closed_sub kt] using h
  | cons q ks ih =>
    haveI : F1.FirstKind q := first.1
    have head := values 0 q rfl first.1
    let tail := fun i => s (i+1)
    have openAll := ih first.2 (F1.HasKind.all (k := q) kt) tail (fun i j hi hj => values (i+1) j hi hj) h
    have res := F1.HasType.inst openAll head
    change F1.HasType d g m ((t.subst (liftSub tail)).subst (oneSub (s 0))) at res
    rw [tySS] at res
    have comp : (fun i => (liftSub tail i).subst (oneSub (s 0))) = s := by
      funext i
      cases i with
      | zero => rfl
      | succ j => exact StateTransition.drop_rename (tail j) (s 0)
    rwa [comp] at res

theorem close_supplier (ctx : F1.FirstContext d) (h : F1.HasType d [] m t) :
    F1.HasType [] [] m (quantify d t) := by
  induction d generalizing t with
  | nil => exact h
  | cons q ds ih =>
    haveI : F1.FirstKind q := ctx.1
    exact ih ctx.2 (.gen (g := []) h)

theorem close_lookup (ctx : F1.FirstContext d) (kp : F1.HasKind [] p .star)
    (h : F1.HasType d [p] (.var 0) t) : F1.HasType [] [p] (.var 0) (quantify d t) := by
  induction d generalizing t with
  | nil => exact h
  | cons q ds ih =>
    haveI : F1.FirstKind q := ctx.1
    apply ih ctx.2 (t := .all q t)
    apply F1.HasType.gen
    simpa only [List.map_cons, List.map_nil, closed_shift (F1.Embedding.hasKind_embed kp)] using h

private def embed (offset i : Nat) : Nat := (offset + i) + 2

private def env (i : Fin n) (v : Ty) (big : List Kind) (offset width : Nat) : Nat → Ty
  | 0 => projection i
  | 1 => v
  | j+2 => retract big offset width j

private theorem env_kind (i : Fin n) (hv : F1.HasKind ds v k) (block : big = l ++ ds ++ r) (j : Nat)
    (hj : (arrows n .star :: k :: big)[j]? = some q) (hq : F1.FirstKind q) :
    F1.HasKind ds (env i v big l.length ds.length j) q := by
  cases j with
  | zero => obtain rfl := Option.some.inj hj; exact projection_kind i
  | succ j =>
    cases j with
    | zero => obtain rfl := Option.some.inj hj; exact hv
    | succ j => exact retract_kind block j hj hq

private theorem restored (kb : F1.HasKind (k :: ds) b .star) (i : Fin n)
    (v : Ty) (big : List Kind) (off : Nat) :
    (b.rename (upRen (embed off))).subst (liftSub (env i v big off ds.length)) = b := by
  rw [tySR]
  refine Eq.trans ?_ (tyIdentity b)
  apply Shared.scoped_sub (F1.Embedding.hasKind_embed kb)
  intro j q hj
  cases j with
  | zero => rfl
  | succ j =>
    change ds[j]? = some q at hj
    have lt := List.getElem?_eq_some_iff.mp hj |>.1
    have inside : off ≤ off+j ∧ off+j < off+ds.length := by omega
    simp [upRen, embed, liftSub, env, retract, inside, Ty.rename]

/-- Join templates with separate contexts and separate first-order inputs.
The common declaration binds both the input and the selector. -/
theorem join_rows [F1.FirstKind k] (ds : Fin n → List Kind) (b v : Fin n → Ty)
    (ctx : ∀ i, F1.FirstContext (ds i)) (kb : ∀ i, F1.HasKind (k :: ds i) (b i) .star)
    (kv : ∀ i, F1.HasKind (ds i) (v i) k) :
    ∃ p, F1.HasType [] [] Term.identity p ∧
      ∀ i, F1.HasType [] [p] (.var 0) (quantify (ds i) (requestType k (b i) (v i))) := by
  obtain ⟨big, first, blocks⟩ := common_context ds ctx
  let left (i : Fin n) := (blocks i).choose
  let right (i : Fin n) := (blocks i).choose_spec.choose
  have block (i : Fin n) : big = left i ++ ds i ++ right i := (blocks i).choose_spec.choose_spec
  let allKs := arrows n .star :: k :: big
  let rows (i : Fin n) := (b i).rename (upRen (embed (left i).length))
  let joined := applyVector (.var 1) rows
  have kind (i : Fin n) : F1.HasKind (k :: allKs) (rows i) .star := by
    apply kind_tail _ (kb i)
    intro j q hj
    change big[(left i).length + j]? = some q
    rw [block i]
    exact block_lookup _ _ _ j hj
  have full : F1.HasKind (k :: allKs) joined .star := by
    apply apply_kind (args := List.ofFn rows) (by simpa using
      (F1.HasKind.var (i := 1) (d := k :: allKs) (k := arrows n .star) rfl))
    intro t ht
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ht
    exact kind i
  have allFirst : F1.FirstContext allKs := ⟨inferInstance, inferInstance, first⟩
  have ident : F1.HasType allKs [] Term.identity (requestType k joined (.var 1)) :=
    .lam (.all full) (.inst (.var rfl (.all full)) (F1.HasKind.var (i := 1) rfl))
  let p := quantify allKs (requestType k joined (.var 1))
  have prod : F1.HasType [] [] Term.identity p := close_supplier allFirst ident
  have kp := F1.Boundary.typing_is_proper prod
  refine ⟨p, prod, ?_⟩
  intro i
  let s := env i (v i) big (left i).length (ds i).length
  have start := F1.HasType.var (i := 0) (d := ds i) (g := [p]) rfl (Shared.closed_kind kp)
  have applied := specialize_prefix allFirst (F1.Boundary.typing_is_proper ident) s (fun j _ => env_kind i (kv i) (block i) j) start
  have selected : Conv (joined.subst (liftSub s)) (b i) := by
    dsimp only [joined]
    rw [StateTransition.vector_sub]
    change Conv (applyVector ((projection i).rename Nat.succ) _) _
    rw [closed_shift (F1.Embedding.hasKind_embed (projection_kind (d := []) i))]
    apply (selects_raw i _).trans
    rw [show (rows i).subst (liftSub s) = b i from restored (kb i) i (v i) big _]
    exact .refl
  have cv : Conv ((requestType k joined (.var 1)).subst s) (requestType k (b i) (v i)) := by
    change Conv (.arr (.all k _) ((instantiate joined (.var 1)).subst s)) _
    rw [instSub]
    exact .arr (.all selected) (LocalKinding.inst_congr selected .refl)
  have wanted := F1.HasKind.arr (.all (kb i)) (F1.Boundary.kind_instantiate (kb i) (kv i))
  exact close_lookup (ctx i) kp (.conv applied
    (ConversionReflection.reflect_conv (F1.Boundary.typing_is_proper applied) wanted cv) wanted)

/-- The common declaration depends on the finite family. Its clients may
introduce any number of first-order quantifiers of different kinds and use
any source type operations. All results and the identity supplier are exact. -/
theorem all_finite [F1.FirstKind k] (hv : F1.HasKind [] v k)
    (t : Fin n → Ty) (kt : ∀ i, F1.HasKind [] (t i) .star)
    (use : ∀ i, HasType [] [highSource k v] (.var 0) (t i)) :
    ∃ p, F1.HasType [] [] Term.identity p ∧ ∀ i, F1.HasType [] [p] (.var 0) (t i) := by
  have rows (i : Fin n) := extract hv (kt i) (use i)
  let ds i := (rows i).choose
  let b i := (rows i).choose_spec.choose
  have spec (i : Fin n) := (rows i).choose_spec.choose_spec
  obtain ⟨p, prod, useP⟩ := join_rows ds b (fun _ => v) (fun i => (spec i).1)
    (fun i => (spec i).2.1) (fun _ => Shared.closed_kind hv)
  exact ⟨p, prod, fun i => .conv (useP i) (ConversionReflection.reflect_conv
    (F1.Boundary.typing_is_proper (useP i)) (kt i) (spec i).2.2) (kt i)⟩

end FrontierResearch.Lowering.QuantifiedClients
