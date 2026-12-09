import FrontierResearch.Lowering.Splice

/-! Exact F₁ criterion for one saturated use of the first projection.

The operator binds the projection, two result variables, and then applies a
fixed argument spine.  Under the explicit scope condition, its exact closed
type W → W is equivalent to an F₁ typing of the selected spine and an F₁
typing of the discarded argument.  The reverse direction uses the shared
projection declaration; the forward direction recovers both judgments from
the original derivation, including arbitrary generalization, instantiation,
and conversion wrappers. -/
namespace FrontierResearch.Lowering.SpliceFirst

open Problem5 Problem5.Omega
open SingleRedex ObserverVariable Splice FixedOperator
open FrontierResearch.Lowering
open ConversionCore ConversionNormal TraceLowering

/- Add unused declarations at the tail of a term context without changing
   any term indices. -/
private theorem append_tail (h : F1.HasType d g m a) (extra : List Ty) :
    F1.HasType d (g ++ extra) m a := by
  induction h generalizing extra with
  | var look hk =>
    obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp look
    exact .var (by simpa [List.getElem?_append, lt] using look) hk
  | lam hk hb ih =>
      exact F1.HasType.lam hk (ih extra)
  | app hf hu ihf ihu => exact .app (ihf extra) (ihu extra)
  | gen hb ih =>
      apply F1.HasType.gen
      rw [List.map_append]
      exact ih _
  | inst hb hk ih => exact .inst (ih extra) hk
  | conv hb cv hk ih => exact .conv (ih extra) cv hk

private theorem under_kind (h : F1.HasType d g m a) (k : Kind) :
    F1.HasType (k :: d) (g.map (Ty.rename Nat.succ)) m (a.rename Nat.succ) := by
  have out := F1Abstraction.type_subst h (e := k :: d)
    (s := fun i => .var (i + 1))
    (fun {i j} look _ => .var (i := i + 1) (by simpa using look))
  have eg : List.map (Ty.subst (fun i => .var (i + 1))) g =
      List.map (Ty.rename Nat.succ) g := by
    apply List.map_congr_left
    intro t _
    exact ConversionNormal.substVarRename t Nat.succ
  rw [eg, ConversionNormal.substVarRename] at out
  exact out

private inductive HeadReplace (s q : Term) : Term → Term → Prop where
  | here : HeadReplace s q s q
  | app : HeadReplace s q f f' → HeadReplace s q (.app f u) (.app f' u)

private theorem apps_head (s q : Term) (vs : List Term) :
    HeadReplace s q (Splice.apps s vs) (Splice.apps q vs) := by
  have lift (f f' : Term) (r : HeadReplace s q f f') (ws : List Term) :
      HeadReplace s q (Splice.apps f ws) (Splice.apps f' ws) := by
    induction ws generalizing f f' with
    | nil => exact r
    | cons v ws ih =>
      simpa [Splice.apps] using ih (r := .app r)
  induction vs with
  | nil => exact .here
  | cons v vs ih =>
    simpa [Splice.apps] using lift (.app s v) (.app q v) (.app .here) vs

private abbrev Invariant (t : Term) (d : List Kind) (g : List Ty) : Prop :=
  g[2]? = some W ∧ ∃ a, F1.HasType d g t a

private theorem invariant_lift (h : Invariant t d g) (k : Kind) :
    Invariant t (k :: d) (g.map (Ty.rename Nat.succ)) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨lt,look⟩ := List.getElem?_eq_some_iff.mp h.1
    have w_ren : W.rename Nat.succ = W := by rfl
    simpa [List.getElem?_map, h.1, w_ren]
  · obtain ⟨a,ht⟩ := h.2
    exact ⟨a.rename Nat.succ, under_kind ht k⟩

private theorem projection_at (h : Invariant t d g)
    (hs : F1.HasType d g s a) :
    F1.HasType d g (.app (.app (.var 2) s) t) a := by
  obtain ⟨b,ht⟩ := h.2
  have r : F1.HasType d g (.var 2) W := .var h.1 (by
    exact .all (.all (.arr (.var rfl) (.arr (.var rfl) (.var rfl)))))
  have r1 := F1.HasType.inst r (F1.Boundary.typing_is_proper hs)
  have r2 := F1.HasType.inst r1 (F1.Boundary.typing_is_proper ht)
  have r2' : F1.HasType d g (.var 2) (.arr a (.arr b a)) := by
    simpa [ObserverVariable.W, instantiate, Ty.subst, liftSub, tySR, tyRS, tyIdentity] using r2
  exact .app (.app r2' hs) ht

private theorem transport_head
    (replace : ∀ {d g a}, Invariant t d g → F1.HasType d g s a → F1.HasType d g q a)
    (h : F1.HasType d g m a) (inv : Invariant t d g) :
    ∀ {m'}, HeadReplace s q m m' → F1.HasType d g m' a := by
  induction h with
  | var look hk =>
    intro m' rel
    cases rel with
    | here => exact replace inv (.var look hk)
  | lam hk hb ih =>
    intro m' rel
    cases rel with
    | here => exact replace inv (.lam hk hb)
  | app hf hu ihf ihu =>
    intro m' rel
    cases rel with
    | here => exact replace inv (.app hf hu)
    | app rel => exact .app (ihf inv rel) hu
  | gen hb ih =>
    intro m' rel
    cases rel with
    | here => exact replace inv (.gen hb)
    | app rel => exact .gen (ih (invariant_lift inv _) (.app rel))
  | inst hb hk ih =>
    intro m' rel
    cases rel with
    | here => exact replace inv (.inst hb hk)
    | app rel => exact .inst (ih inv (.app rel)) hk
  | conv hb cv hk ih =>
    intro m' rel
    cases rel with
    | here => exact replace inv (.conv hb cv hk)
    | app rel => exact .conv (ih inv (.app rel)) cv hk

private theorem w_kind (d : List Kind) : F1.HasKind d W .star :=
  .all (.all (.arr (.var rfl) (.arr (.var rfl) (.var rfl))))

private theorem sufficiency {s t : Term} {vs : List Term}
    (sc : Splice.Scoped s t vs)
    (hs : F1.HasType D G (Splice.apps s vs) X)
    (ht : ∃ a, F1.HasType D G t a) :
    F1.HasType [] [] (Splice.operator s t vs) (.arr W W) := by
  obtain ⟨a, ht⟩ := ht
  have hs' : F1.HasType D (G ++ [W]) (Splice.apps s vs) X :=
    append_tail hs [W]
  have ht' : F1.HasType D (G ++ [W]) t a := append_tail ht [W]
  have inv : Invariant t D (G ++ [W]) := by
    refine ⟨?_, ⟨a, ht'⟩⟩
    simp [Splice.G, Splice.X, Splice.Y, W]
  let q : Term := .app (.app (.var 2) s) t
  have body : F1.HasType D (G ++ [W]) (Splice.apps q vs) X := by
    exact transport_head (fun inv hs => projection_at inv hs)
      hs' inv (apps_head s q vs)
  unfold Splice.operator
  apply F1.HasType.lam (w_kind [])
  apply F1.HasType.gen (k := .star)
  apply F1.HasType.gen (k := .star)
  apply F1.HasType.lam (F1.HasKind.var (i := 1) rfl)
  apply F1.HasType.lam (F1.HasKind.var (i := 0) rfl)
  exact body

private theorem conv_rename (h : F1.Conv d .star a b) :
    F1.Conv (q :: d) .star (a.rename Nat.succ) (b.rename Nat.succ) := by
  apply ConversionReflection.reflect_conv
  · exact F1.Boundary.kind_rename (F1.conv_wellKinded h).1
      (fun {i _} hi => by simpa using hi)
  · exact F1.Boundary.kind_rename (F1.conv_wellKinded h).2
      (fun {i _} hi => by simpa using hi)
  · exact ConversionNormal.convRename (F1.Embedding.conv_embed h) Nat.succ

private theorem retype_ctx
    (h : F1.HasType d g m a) (g' : List Ty)
    (env : ∀ {i : Nat} {t}, g[i]? = some t →
      ∃ u, g'[i]? = some u ∧ F1.Conv d .star u t) :
    F1.HasType d g' m a := by
  induction h generalizing g' with
  | var look hk =>
    obtain ⟨u, look', cv⟩ := env look
    exact .conv (.var look' (F1.conv_wellKinded cv).1) cv hk
  | @lam d0 a0 g0 m0 b0 hk hb ih =>
    apply F1.HasType.lam hk
    apply ih (a0 :: g')
    intro i t look
    cases i with
    | zero =>
      have eq : a0 = t := Option.some.inj (by simpa using look)
      subst t
      exact ⟨a0, rfl, .refl hk⟩
    | succ i =>
      obtain ⟨u, look', cv⟩ := env (by simpa using look)
      exact ⟨u, by simpa using look', cv⟩
  | app hf hu ihf ihu => exact .app (ihf g' env) (ihu g' env)
  | gen hb ih =>
    apply F1.HasType.gen
    apply ih (g'.map (Ty.rename Nat.succ))
    intro i t look
    rw [List.getElem?_map] at look
    obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp look
    obtain ⟨u, hu, cv⟩ := env hv
    have targetLook : (g'.map (Ty.rename Nat.succ))[i]? =
        some (u.rename Nat.succ) := by
      simpa using congrArg (Option.map (Ty.rename Nat.succ)) hu
    exact ⟨u.rename Nat.succ, targetLook, conv_rename cv⟩
  | inst hb hk ih => exact .inst (ih g' env) hk
  | conv hb cv hk ih => exact .conv (ih g' env) cv hk

private theorem subst_rename_by (m : Term) (r : Nat → Nat) (s : Nat → Term)
    (hv : ∀ i, s (r i) = .var i) :
    Subject.subst s (Subject.rename r m) = m := by
  induction m generalizing r s with
  | var i => exact hv i
  | lam b ih =>
      simp only [Subject.rename, Subject.subst]
      apply congrArg Term.lam
      apply ih (r := upRen r) (s := Subject.lift s)
      intro i
      cases i with
      | zero => rfl
      | succ i => simp [Subject.lift, upRen, hv, Subject.rename]
  | app f u ihf ihu =>
      simp only [Subject.rename, Subject.subst]
      rw [ihf r s hv, ihu r s hv]

private theorem inst_rename (m u : Term) :
    Subject.inst (Subject.rename Nat.succ m) u = m := by
  exact subst_rename_by m Nat.succ (Subject.one u) (by
    intro i
    rfl)

private theorem projection_step (f u : Term) :
    Subject.Steps (.app (.app K f) u) f := by
  apply Subject.Steps.cons (.left (.beta _ _))
  have eq0 : Subject.inst (Term.lam (Term.var 1)) f =
      Term.lam (Subject.rename Nat.succ f) := by rfl
  rw [eq0]
  apply Subject.Steps.cons (.beta _ _)
  rw [inst_rename]
  exact .refl _

private def liftN : Nat → (Nat → Term) → Nat → Term
  | 0, s => s
  | n+1, s => Subject.lift (liftN n s)

private theorem liftN_one_var (n i : Nat) (hi : i < n) :
    liftN n (Subject.one K) i = .var i := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero => rfl
    | succ i =>
      simp only [liftN, Subject.lift]
      rw [ih i (by omega)]
      rfl

private theorem subst_liftN (n : Nat) (m : Term) (scope : freeWidth m ≤ n) :
    Subject.subst (liftN n (Subject.one K)) m = m := by
  induction m generalizing n with
  | var i =>
    have hi : i < n := by change i + 1 ≤ n at scope; omega
    exact liftN_one_var n i hi
  | lam b ih =>
    apply congrArg Term.lam
    apply ih (n := n + 1)
    simp only [freeWidth] at scope
    omega
  | app f u ihf ihu =>
    simp only [Subject.subst]
    rw [ihf (n := n) (Nat.le_trans (Nat.le_max_left _ _) scope),
      ihu (n := n) (Nat.le_trans (Nat.le_max_right _ _) scope)]

private theorem subst_apps (s : Nat → Term) (f : Term) (vs : List Term) :
    Subject.subst s (Splice.apps f vs) =
      Splice.apps (Subject.subst s f) (vs.map (Subject.subst s)) := by
  induction vs generalizing f with
  | nil => rfl
  | cons v vs ih =>
    simpa [Splice.apps, Subject.subst] using
      ih (f := .app f v)

private theorem subst_spine (s t : Term) (vs : List Term)
    (sc : Splice.Scoped s t vs) :
    Subject.subst (liftN 2 (Subject.one K))
        (Splice.apps (.app (.app (.var 2) s) t) vs) =
      Splice.apps (.app (.app K s) t) vs := by
  rw [subst_apps]
  have hs : Subject.subst (liftN 2 (Subject.one K)) s = s :=
    subst_liftN 2 s sc.1
  have ht : Subject.subst (liftN 2 (Subject.one K)) t = t :=
    subst_liftN 2 t sc.2.1
  have hv : ∀ v ∈ vs,
      Subject.subst (liftN 2 (Subject.one K)) v = v := by
    intro v hv
    exact subst_liftN 2 v (sc.2.2 v hv)
  have hvs : vs.map (Subject.subst (liftN 2 (Subject.one K))) = vs := by
    have map_id : vs.map id = vs := by
      induction vs with
      | nil => rfl
      | cons v vs ih => simp [ih]
    calc
      vs.map (Subject.subst (liftN 2 (Subject.one K))) =
          (vs.map id).map (Subject.subst (liftN 2 (Subject.one K))) := by
            rw [map_id]
      _ = vs.map id := by
        rw [List.map_map]
        apply List.map_congr_left
        intro v hv'
        simpa using hv v hv'
      _ = vs := map_id
  rw [hvs]
  simp only [Subject.subst, hs, ht]
  rfl

private theorem apps_congr (h : Subject.Steps f g) (vs : List Term) :
    Subject.Steps (Splice.apps f vs) (Splice.apps g vs) := by
  induction vs generalizing f g with
  | nil => simpa [Splice.apps] using h
  | cons v vs ih =>
    simpa [Splice.apps] using
      ih (f := .app f v) (g := .app g v) (h := h.under_app (.refl _))

private theorem operator_reduces (s t : Term) (vs : List Term)
    (sc : Splice.Scoped s t vs) :
    Subject.Steps (.app (Splice.operator s t vs) K)
      (.lam (.lam (Splice.apps s vs))) := by
  unfold Splice.operator
  apply Subject.Steps.cons (.beta _ _)
  have eq : Subject.inst
      (.lam (.lam (Splice.apps (.app (.app (.var 2) s) t) vs))) K =
      .lam (.lam (Splice.apps (.app (.app K s) t) vs)) := by
    change Term.lam (Term.lam
      (Subject.subst (liftN 2 (Subject.one K))
        (Splice.apps (.app (.app (.var 2) s) t) vs))) = _
    rw [subst_spine s t vs sc]
  rw [eq]
  exact (apps_congr (projection_step s t) vs).under_lam.under_lam

private def firstFill : Kind → Ty
  | .star => .all .star (.var 0)
  | .arr .star k => .abs .star (firstFill k)
  | .arr _ _ => .all .star (.var 0)

private theorem firstFill_kind (d : List Kind) (k : Kind)
    (hk : F1.FirstKind k) : F1.HasKind d (firstFill k) k := by
  cases k with
  | star => exact .all (.var rfl)
  | arr q k =>
    cases q with
    | star =>
      have hk' : F1.FirstKind k :=
        ⟨by simpa [F1.firstKind] using hk.ok⟩
      exact .abs (firstFill_kind (.star :: d) k hk')
    | arr q r =>
      have bad : false = true := by
        simpa [F1.firstKind] using hk.ok
      cases bad

private theorem reopen_ctx (g : List Ty) (k : Kind) :
    (g.map (Ty.rename Nat.succ)).map
        (Ty.subst (FiniteClients.oneSub (firstFill k))) = g := by
  induction g with
  | nil => rfl
  | cons t ts ih =>
    simp [tySR, FiniteClients.oneSub, tyIdentity, ih]

private theorem forget_gen
    (h : F1.HasType (k :: d) (g.map (Ty.rename Nat.succ)) m a)
    (hk : F1.FirstKind k) : ∃ b, F1.HasType d g m b := by
  have out := F1Abstraction.type_subst h (e := d)
    (s := FiniteClients.oneSub (firstFill k))
    (fun {i j} look _ => by
      cases i with
      | zero =>
        have eq : k = j := Option.some.inj look
        exact eq ▸ firstFill_kind d k hk
      | succ i => exact .var (by simpa using look))
  rw [reopen_ctx g k] at out
  exact ⟨_, out⟩

private theorem forget_gen_arr
    (h : F1.HasType (k :: d) (g.map (Ty.rename Nat.succ)) m (.arr a b))
    (hk : F1.FirstKind k) :
    ∃ a' b', F1.HasType d g m (.arr a' b') := by
  have out := F1Abstraction.type_subst h (e := d)
    (s := FiniteClients.oneSub (firstFill k))
    (fun {i j} look _ => by
      cases i with
      | zero =>
        have eq : k = j := Option.some.inj look
        exact eq ▸ firstFill_kind d k hk
      | succ i => exact .var (by simpa using look))
  rw [reopen_ctx g k] at out
  exact ⟨_, _, out⟩

private theorem forget_gen_pair
    (hf : F1.HasType (k :: d) (g.map (Ty.rename Nat.succ)) f (.arr p q))
    (hu : F1.HasType (k :: d) (g.map (Ty.rename Nat.succ)) u p)
    (hk : F1.FirstKind k) :
    ∃ p' q', F1.HasType d g f (.arr p' q') ∧
      F1.HasType d g u p' := by
  let s : Nat → Ty := FiniteClients.oneSub (firstFill k)
  have valid : ∀ {i j}, (k :: d)[i]? = some j → F1.FirstKind j →
      F1.HasKind d (s i) j := by
    intro i j look _
    cases i with
    | zero =>
      have eq : k = j := Option.some.inj look
      exact eq ▸ firstFill_kind d k hk
    | succ i => exact .var (by simpa [s] using look)
  have outf := F1Abstraction.type_subst hf (e := d) valid
  have outu := F1Abstraction.type_subst hu (e := d) valid
  rw [reopen_ctx g k] at outf outu
  exact ⟨p.subst s, q.subst s, outf, outu⟩

private theorem app_parts
    (h : F1.HasType d g m a) :
    ∀ {f u}, m = .app f u →
      ∃ p q, F1.HasType d g f (.arr p q) ∧ F1.HasType d g u p := by
  induction h with
  | var => intro f u hm; cases hm
  | lam => intro f u hm; cases hm
  | app hf hu => intro f u hm; cases hm; exact ⟨_, _, hf, hu⟩
  | gen hb ih =>
    intro f u hm
    obtain ⟨p, q, hf, hu⟩ := ih hm
    exact forget_gen_pair hf hu inferInstance
  | inst hb hk ih => exact ih
  | conv hb cv hk ih => exact ih

private theorem apps_head_typed
    (h : F1.HasType d g (Splice.apps f vs) a) :
    ∃ b, F1.HasType d g f b := by
  induction vs generalizing f a with
  | nil => exact ⟨a, h⟩
  | cons v vs ih =>
    obtain ⟨b, hb⟩ := ih (f := .app f v) (a := a) h
    obtain ⟨p, q, hf, hu⟩ := app_parts hb rfl
    exact ⟨_, hf⟩

private theorem x_kind : F1.HasKind D X .star := .var rfl

private theorem y_kind : F1.HasKind D Y .star := .var rfl

private theorem retype_head_wf
    (h : F1.HasType d (a :: tail) m b)
    (cv : F1.Conv d .star x a)
    (wf : ∀ {i : Nat} {t : Ty}, tail[i]? = some t → F1.HasKind d t .star) :
    F1.HasType d (x :: tail) m b := by
  apply retype_ctx h (x :: tail)
  intro i t look
  cases i with
  | zero =>
    have eq : a = t := Option.some.inj (by simpa using look)
    subst t
    exact ⟨x, rfl, cv⟩
  | succ i =>
    have tailLook : tail[i]? = some t := by simpa using look
    exact ⟨t, by simpa using tailLook, .refl (wf tailLook)⟩

private theorem open_W {g : List Ty} {m : Term}
    (h : F1.HasType [] g m W) :
    F1.HasType D g m (.arr X (.arr Y X)) := by
  have out := F1Abstraction.type_subst h (e := D)
    (s := fun i => .var i)
    (fun {i j} look _ => by simp at look)
  have map_id : ∀ xs : List Ty,
      xs.map (Ty.subst (fun i => .var i)) = xs := by
    intro xs
    induction xs with
    | nil => rfl
    | cons t ts ih => simp [tyIdentity, ih]
  have ctx_eq := map_id g
  rw [ctx_eq, tyIdentity] at out
  have hxy := F1.HasType.inst (F1.HasType.inst out x_kind) y_kind
  simpa [ObserverVariable.W, instantiate, Ty.subst, liftSub, tySR, tyRS,
    tyIdentity] using hxy

private theorem extract_apps {s : Term} {vs : List Term}
    (h : F1.HasType [] [] (.lam (.lam (Splice.apps s vs))) W) :
    F1.HasType D G (Splice.apps s vs) X := by
  have opened := open_W h
  obtain ⟨a, b, hx, cdom, ccod⟩ := F1Abstraction.arrow_view opened
  have hx' := retype_head_wf hx cdom (by simp [ObserverVariable.W, W])
  have hx'' := F1.HasType.conv hx' ccod
    (.arr y_kind x_kind)
  obtain ⟨a', b', hy, cdom', ccod'⟩ := F1Abstraction.arrow_view hx''
  have hy' := retype_head_wf hy cdom' (by
    intro i t look
    cases i with
    | zero =>
      have eq : X = t := Option.some.inj (by simpa using look)
      subst t
      exact x_kind
    | succ i => simp at look)
  exact F1.HasType.conv hy' ccod' x_kind

private theorem extract_t {s t : Term} {vs : List Term}
    (sc : Splice.Scoped s t vs)
    (h : F1.HasType [] [] (Splice.operator s t vs) (.arr W W)) :
    ∃ a, F1.HasType D G t a := by
  obtain ⟨a, b, hbody, cdom, ccod⟩ := F1Abstraction.arrow_view h
  have hbodyW := retype_head_wf hbody cdom (by simp)
  have hbodyExact := F1.HasType.conv hbodyW ccod (w_kind [])
  have hbodyXY := open_W hbodyExact
  obtain ⟨a', b', hx, cdom', ccod'⟩ := F1Abstraction.arrow_view hbodyXY
  have hx' := retype_head_wf hx cdom' (by
    intro i t look
    cases i with
    | zero =>
      have eq : W = t := Option.some.inj (by simpa using look)
      subst t
      exact w_kind D
    | succ i => simp at look)
  have hxExact := F1.HasType.conv hx' ccod' (.arr y_kind x_kind)
  obtain ⟨a'', b'', hy, cdom'', ccod''⟩ :=
    F1Abstraction.arrow_view hxExact
  have hy' := retype_head_wf hy cdom'' (by
    intro i t look
    cases i with
    | zero =>
      have eq : X = t := Option.some.inj (by simpa using look)
      subst t
      exact x_kind
    | succ i =>
      cases i with
      | zero =>
        have eq : W = t := Option.some.inj (by simpa using look)
        subst t
        exact w_kind D
      | succ i => simp at look)
  obtain ⟨_, hbase⟩ := apps_head_typed hy'
  obtain ⟨p, q, hf, ht⟩ := app_parts hbase rfl
  exact ⟨p, by
    simpa [Splice.G] using FixedOperator.take_context ht sc.2.1⟩

private theorem k_first (g : List Ty) : F1.HasType [] g K W :=
  .gen (.gen (.lam (.var rfl) (.lam (.var rfl)
    (.var (i := 1) rfl (.var rfl)))))

private theorem necessity {s t : Term} {vs : List Term}
    (sc : Splice.Scoped s t vs)
    (h : F1.HasType [] [] (Splice.operator s t vs) (.arr W W)) :
    F1.HasType D G (Splice.apps s vs) X ∧
      ∃ a, F1.HasType D G t a := by
  have happ := F1.HasType.app h (k_first [])
  have hred := SubjectPreservation.typing_steps happ (by
    intro z hz
    simp at hz)
    (operator_reduces s t vs sc)
  exact ⟨extract_apps hred, extract_t sc h⟩

theorem first_iff {s t : Term} {vs : List Term}
    (sc : Splice.Scoped s t vs) :
    (F1.HasType [] [] (Splice.operator s t vs) (.arr W W) ↔
      (F1.HasType D G (Splice.apps s vs) X ∧
        ∃ a, F1.HasType D G t a)) := by
  constructor
  · exact necessity sc
  · rintro ⟨hs, ht⟩
    exact sufficiency sc hs ht

end FrontierResearch.Lowering.SpliceFirst
