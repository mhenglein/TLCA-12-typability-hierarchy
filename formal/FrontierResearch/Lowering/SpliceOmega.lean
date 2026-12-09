import FrontierResearch.Lowering.Splice

/-! The unrestricted Fω characterization for the saturated splice of issue #53.

The proof deliberately stays in Fω.  The selected argument is recovered by
specializing the outer variable to `K`; the converse replays the source
derivation after replacing its leftmost head by `r s t`.  Administrative
generalization, instantiation and conversion are retained on both paths.
-/
namespace FrontierResearch.Lowering.SpliceOmega

open Problem5 Problem5.Omega
open Splice ObserverVariable
open ConversionCore LocalKinding LocalSubstitution PointwiseSource
open NormalSpine NormalInversion
open FiniteClients
open ProducersSyntax
open SingleRedex

private theorem w_kind (d : List Kind) : HasKind d W .star :=
  .all (.all (.arr (.var rfl) (.arr (.var rfl) (.var rfl))))

private theorem w_rename : W.rename Nat.succ = W := by
  rfl

private def filler : Kind → Ty
  | .star => Rigid.unitTy
  | .arr k j => .abs k (filler j)

private theorem filler_kind (d : List Kind) (k : Kind) : HasKind d (filler k) k := by
  induction k generalizing d with
  | star => exact .all (.arr (.var rfl) (.var rfl))
  | arr k j ihk ihj => exact .abs (ihj (k :: d))

private theorem reopen (g : List Ty) (a : Ty) :
    (g.map (Ty.rename Nat.succ)).map (Ty.subst (oneSub a)) = g := by
  induction g with
  | nil => rfl
  | cons t ts ih => simp [tySR, oneSub, tyIdentity, ih]

private theorem cons_get_succ {α : Type} {x : α} {xs : List α}
    {i : Nat} {a : α} (h : xs[i]? = some a) :
    (x :: xs)[i + 1]? = some a := by
  simpa using h

/- Rebuild a derivation after changing only its term declarations by
  conversion.  The orientation is `new declaration -> old declaration`.
  This is used to turn the declarations exposed by lambda inversion into the
  fixed `Y, X, W` context. -/
private theorem retype_ctx
    (h : HasType d g m a) (out : List Ty)
    (env : ∀ {i : Nat} {t : Ty}, g[i]? = some t →
      ∃ u, out[i]? = some u ∧ HasKind d u .star ∧ Conv u t) :
    HasType d out m a := by
  induction h generalizing out with
  | var look hk =>
    obtain ⟨u, here, hu, cv⟩ := env look
    exact .conv (.var here hu) cv hk
  | lam hk hb ih =>
    apply HasType.lam hk
    apply ih
    intro i t look
    cases i with
    | zero => cases look; exact ⟨_, rfl, hk, .refl⟩
    | succ i => exact env look
  | app hf hu ihf ihu => exact .app (ihf out env) (ihu out env)
  | @gen q d g m b _ ih =>
    apply HasType.gen
    apply ih (out.map (Ty.rename Nat.succ))
    intro i t look
    rw [List.getElem?_map] at look
    obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp look
    obtain ⟨u, hu, hk, cv⟩ := env hv
    refine ⟨u.rename Nat.succ, ?_, ?_, ?_⟩
    · exact Finite.map_getElem? _ hu
    · exact omega_rename hk (fun {_ _} h => h)
    · exact ConversionNormal.convRename cv Nat.succ
  | inst hb hk ih => exact .inst (ih out env) hk
  | conv hb cv hk ih => exact .conv (ih out env) cv hk

private theorem take_context (h : HasType d g m a) (scope : freeWidth m ≤ n) :
    HasType d (g.take n) m a := by
  induction h generalizing n with
  | @var g i a d look hk =>
    have hi : i < n := by change i + 1 ≤ n at scope; omega
    exact .var (by simpa [List.getElem?_take, hi] using look) hk
  | @lam d a g m b hk hb ih =>
    have next : freeWidth m ≤ n + 1 := by
      simp only [freeWidth] at scope
      omega
    exact HasType.lam hk (ih (n := n + 1) next)
  | app hf hu ihf ihu =>
    exact .app (ihf (Nat.max_le.mp scope).1) (ihu (Nat.max_le.mp scope).2)
  | gen hb ih =>
    apply HasType.gen
    simpa only [List.map_take] using ih scope
  | inst hb hk ih => exact .inst (ih scope) hk
  | conv hb cv hk ih => exact .conv (ih scope) cv hk

private theorem weaken_tail (h : HasType d g m a) (hk : HasKind d q .star) :
    HasType d (g ++ [q]) m a := by
  induction h generalizing q with
  | @var g i a d look ha =>
    have hi := (List.getElem?_eq_some_iff.mp look).1
    exact .var ((List.getElem?_append_left hi).trans look) ha
  | @lam d a g m b ha hb ih =>
    exact HasType.lam ha (by simpa [List.cons_append] using ih hk)
  | app hf hu ihf ihu => exact .app (ihf hk) (ihu hk)
  | @gen k d g m b _ ih =>
    apply HasType.gen
    simpa [List.map_append] using
      ih (q := q.rename Nat.succ)
        (omega_rename hk (fun {_ _} h => h))
  | inst hb ha ih => exact .inst (ih hk) ha
  | conv hb cv ha ih => exact .conv (ih hk) cv ha

/- Every application-descendant of a typed subject remains typed at some
  result type.  The only non-local case is `gen`; a filler for the newly bound
  kind restores the original declarations. -/
inductive AppChild (u : Term) : Term → Prop where
  | left (f v : Term) : AppChild u f → AppChild u (.app f v)
  | right (f v : Term) : AppChild u v → AppChild u (.app f v)

private theorem child_typing (h : HasType d g m a) (child : AppChild u m) :
    ∃ b, HasType d g u b := by
  induction h generalizing u with
  | var => cases child
  | lam => cases child
  | app hf hu ihf ihu =>
    cases child with
    | left _ _ c => exact ihf c
    | right _ _ c => exact ihu c
  | @gen q d g m b _ ih =>
    obtain ⟨c, hc⟩ := ih child
    have restored := PointwiseSource.substitute_types hc
      (LocalSubstitution.single_valid (filler_kind d q))
    rw [reopen] at restored
    exact ⟨_, restored⟩
  | inst hb hk ih => exact ih child
  | conv hb cv hk ih => exact ih child

/- The Fω analogue of the existing F₁ subject-preservation lemma.  It is
  needed only for the two beta steps after replacing `r` by `K`. -/
private abbrev WellFormed (d : List Kind) (g : List Ty) :=
  ∀ t ∈ g, HasKind d t .star

private abbrev TypedSub (d : List Kind) (g g' : List Ty) (s : Nat → Term) :=
  ∀ {i t}, g[i]? = some t → HasType d g' (s i) t

private theorem typing_rename (h : HasType d g m a) (r : Nat → Nat)
    {g' : List Ty}
    (env : ∀ {i t}, g[i]? = some t → g'[r i]? = some t) :
    HasType d g' (Subject.rename r m) a := by
  induction h generalizing g' r with
  | var look hk => exact .var (env look) hk
  | @lam d a g m b hk hb ih =>
    apply HasType.lam hk
    apply ih (r := upRen r)
    intro i t look
    cases i with
    | zero => exact look
    | succ i =>
      have hi := env look
      exact cons_get_succ hi
  | app hf hu ihf ihu => exact .app (ihf r env) (ihu r env)
  | gen hb ih =>
    apply HasType.gen
    apply ih (r := r)
    intro i t look
    rw [List.getElem?_map] at look
    obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp look
    simpa using congrArg (Option.map (Ty.rename Nat.succ)) (env hv)
  | inst hb hk ih => exact .inst (ih r env) hk
  | conv hb cv hk ih => exact .conv (ih r env) cv hk

private theorem wellFormed_map_rename
    (wf : WellFormed d g) (q : Kind) :
    WellFormed (q :: d) (g.map (Ty.rename Nat.succ)) := by
  intro t ht
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp ht
  exact omega_rename (wf a ha) (fun {_ _} h => h)

private theorem typing_subst (h : HasType d g m a) (wf : WellFormed d g)
    {g' : List Ty} {s : Nat → Term}
    (hs : TypedSub d g g' s) :
    HasType d g' (Subject.subst s m) a := by
  induction h generalizing g' s with
  | var look hk => exact hs look
  | @lam d a g m b hk hb ih =>
    apply HasType.lam hk
    apply ih
    · intro t ht
      rcases List.mem_cons.mp ht with rfl | tail
      · exact hk
      · exact wf t tail
    · intro i t look
      cases i with
      | zero =>
        have eq : a = t := Option.some.inj (by simpa using look)
        exact eq ▸ .var (g := a :: g') rfl hk
      | succ i =>
        have hi := hs look
        have shifted := typing_rename hi Nat.succ
          (g' := a :: g') (fun {_ _} h => by
            exact cons_get_succ h)
        simpa [Subject.lift, upRen] using shifted
  | app hf hu ihf ihu => exact .app (ihf wf hs) (ihu wf hs)
  | @gen q d m b g _ ih =>
    apply HasType.gen
    apply ih
    · exact wellFormed_map_rename wf q
    · intro i t look
      rw [List.getElem?_map] at look
      obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp look
      have hsub := hs hv
      have shifted := PointwiseSource.substitute_types (e := q :: d) hsub
        (s := fun i => .var (i + 1))
        (fun {i j} h => .var (i := i + 1) (cons_get_succ h))
      rw [List.map_congr_left (fun x _ => ConversionNormal.substVarRename x Nat.succ)] at shifted
      rw [ConversionNormal.substVarRename v Nat.succ] at shifted
      exact shifted
  | inst hb hk ih => exact .inst (ih wf hs) hk
  | conv hb cv hk ih => exact .conv (ih wf hs) cv hk

private theorem typing_inst (hbody : HasType d (a :: g) body b)
    (harg : HasType d g arg a) (wf : WellFormed d g) :
    HasType d g (Subject.inst body arg) b := by
  have wa := LocalKinding.proper harg
  have wfbody : WellFormed d (a :: g) := by
    intro t ht
    rcases List.mem_cons.mp ht with rfl | tail
    · exact wa
    · exact wf t tail
  apply typing_subst hbody wfbody
  intro i t look
  cases i with
  | zero =>
    have eq : a = t := Option.some.inj (by simpa using look)
    exact eq ▸ harg
  | succ i =>
    have ht : g[i]? = some t := by simpa using look
    have htk := wf t (List.mem_of_getElem? ht)
    simpa [Subject.inst, Subject.one] using
      (HasType.var (d := d) (g := g) ht htk)

private inductive LambdaView (body : Term) : List Kind → List Ty → Ty → Prop where
  | arrow : HasKind d a .star → HasType d (a :: g) body b →
      LambdaView body d g (.arr a b)
  | all : LambdaView body (k :: d) (g.map (Ty.rename Nat.succ)) b →
      LambdaView body d g (.all k b)

private theorem lambda_view_sub (v : LambdaView body d g t)
    (env : LocalSubstitution.Valid d e s) :
    LambdaView body e (g.map (Ty.subst s)) (t.subst s) := by
  induction v generalizing e s with
  | arrow hk hb =>
    apply LambdaView.arrow
    · exact LocalKinding.kind_subst hk env
    · simpa only [List.map_cons] using PointwiseSource.substitute_types hb env
  | all inner ih =>
    apply LambdaView.all
    rw [← NormalInversion.shift_ctx]
    exact ih (LocalSubstitution.lift_valid env)

private abbrev LambdaReach d g body t :=
  ∃ u, LambdaView body d g u ∧ Conv u t

private theorem lambda_use_all
    (h : LambdaReach d g body (.all k t)) (ha : HasKind d a k) :
    LambdaReach d g body (instantiate t a) := by
  obtain ⟨u, v, cv⟩ := h
  cases v with
  | arrow => exact (NormalInversion.arrow_not_all cv).elim
  | all inner =>
    obtain ⟨rfl, bodies⟩ := NormalInversion.all_parts cv
    have opened := lambda_view_sub inner (LocalSubstitution.single_valid ha)
    rw [reopen] at opened
    exact ⟨_, opened, LocalKinding.inst_congr bodies .refl⟩

private theorem lambda_reach (h : HasType d g m t) :
    ∀ body, m = .lam body → LambdaReach d g body t := by
  induction h with
  | var => intro _ bad; cases bad
  | lam hk hb _ => intro _ eq; cases eq; exact ⟨_, .arrow hk hb, .refl⟩
  | app => intro _ bad; cases bad
  | gen _ ih =>
    intro body eq
    obtain ⟨u, v, cv⟩ := ih body eq
    exact ⟨_, .all v, .all cv⟩
  | inst _ hk ih => intro body eq; exact lambda_use_all (ih body eq) hk
  | conv _ cv _ ih =>
    intro body eq
    obtain ⟨u, v, prior⟩ := ih body eq
    exact ⟨_, v, prior.trans cv⟩

private theorem arrow_lambda_kind (h : HasType d g (.lam m) (.arr a b)) :
    ∃ x y, HasKind d x .star ∧ HasType d (x :: g) m y ∧
      Conv x a ∧ Conv y b := by
  obtain ⟨u, view, cv⟩ := lambda_reach h m rfl
  cases view with
  | all => exact (NormalInversion.arrow_not_all cv.sym).elim
  | arrow hk body =>
    obtain ⟨_, l, r⟩ := ConversionCore.convJoin cv
    obtain ⟨_, _, rfl, lx, ly⟩ := TraceLowering.star_arrow l
    obtain ⟨_, _, eq, rx, ry⟩ := TraceLowering.star_arrow r
    obtain ⟨rfl, rfl⟩ := Ty.arr.inj eq
    exact ⟨_, _, hk, body,
      (ConversionCore.starToConv lx).trans (ConversionCore.starToConv rx).sym,
      (ConversionCore.starToConv ly).trans (ConversionCore.starToConv ry).sym⟩

private theorem typing_step (h : HasType d g m a) (wf : WellFormed d g)
    (step : Subject.Step m n) : HasType d g n a := by
  induction h generalizing n with
  | var => cases step
  | @lam d a g m b hk hb ih =>
    cases step with
    | lam inner => exact HasType.lam hk (ih (fun t ht => by
      rcases List.mem_cons.mp ht with rfl | tail
      · exact hk
      · exact wf t tail) inner)
  | @app d g f a b u hf hu ihf ihu =>
    cases step with
    | beta body arg =>
      obtain ⟨a', b', ka', hbody, cdom, ccod⟩ := arrow_lambda_kind hf
      have hu' := HasType.conv hu cdom.sym ka'
      have wfbody : WellFormed d (a' :: g) := by
        intro t ht
        rcases List.mem_cons.mp ht with rfl | tail
        · exact ka'
        · exact wf t tail
      exact HasType.conv (typing_inst hbody hu' wf) ccod
        (LocalKinding.proper (.app hf hu))
    | left inner => exact .app (ihf wf inner) hu
    | right inner => exact .app hf (ihu wf inner)
  | @gen q d m b g _ ih => exact HasType.gen (ih (wellFormed_map_rename wf q) step)
  | inst hb hk ih => exact .inst (ih wf step) hk
  | conv hb cv hk ih => exact .conv (ih wf step) cv hk

private theorem typing_steps (h : HasType d g m a) (wf : WellFormed d g)
    (steps : Subject.Steps m n) : HasType d g n a := by
  induction steps generalizing a with
  | refl => exact h
  | cons step rest ih => exact ih (typing_step h wf step)

/- Replace the leftmost head `s` by `r s t`, preserving all trailing rules in
  a source derivation.  The `AppChild`/substitution lemmas above are separate
  so the two obligations of #53 remain visible. -/
inductive Replace (s new : Term) : Term → Term → Prop where
  | base : Replace s new s new
  | app : Replace s new f f' → Replace s new (.app f u) (.app f' u)

private theorem replace_apps (r : Replace s new f f') :
    Replace s new (apps f vs) (apps f' vs) := by
  induction vs generalizing f f' with
  | nil => exact r
  | cons v vs ih =>
    simp only [apps, List.foldl_cons]
    exact ih (.app r)

private theorem selected_typing
    (hr : HasType d g (.var 2) W)
    (hs : HasType d g s a) (ht : HasType d g t b) :
    HasType d g (.app (.app (.var 2) s) t) a := by
  have ka := LocalKinding.proper hs
  have kb := LocalKinding.proper ht
  have r₁ := HasType.inst hr ka
  have r₂ := HasType.inst r₁ kb
  unfold instantiate at r₂
  change HasType d g (.var 2)
    (.arr ((a.rename Nat.succ).subst (oneSub b))
      (.arr b ((a.rename Nat.succ).subst (oneSub b)))) at r₂
  rw [StateTransition.drop_rename] at r₂
  have r₂' : HasType d g (.var 2) (.arr a (.arr b a)) := by
    exact r₂
  exact HasType.app (HasType.app r₂' hs) ht

private theorem replace_typing
    (h : HasType d g m a)
    (r : Replace s (.app (.app (.var 2) s) t) m m')
    (hr : HasType d g (.var 2) W) (ht : HasType d g t b) :
    HasType d g m' a := by
  revert r
  revert m'
  revert ht
  revert b
  induction h with
  | var look hk =>
    intro b ht m' r
    cases r with
    | base => exact selected_typing hr (HasType.var look hk) ht
  | lam hk hb ih =>
    intro b ht m' r
    cases r with
    | base => exact selected_typing hr (HasType.lam hk hb) ht
  | app hf hu ihf ihu =>
    intro b ht m' r
    cases r with
    | base => exact selected_typing hr (HasType.app hf hu) ht
    | app rprev => exact HasType.app (ihf hr ht rprev) hu
  | @gen q d g m b hb ih =>
    intro b' ht m' r
    cases r with
    | base => exact selected_typing hr (HasType.gen hb) ht
    | app rprev =>
      have hr' := PointwiseSource.under_binder hr q
      have ht' := PointwiseSource.under_binder ht q
      simpa [w_rename] using HasType.gen (ih hr' ht' (.app rprev))
  | inst hb hk ih =>
    intro b ht m' r
    cases r with
    | base => exact selected_typing hr (HasType.inst hb hk) ht
    | app rprev => exact HasType.inst (ih hr ht (.app rprev)) hk
  | conv hb cv hk ih =>
    intro b ht m' r
    cases r with
    | base => exact selected_typing hr (HasType.conv hb cv hk) ht
    | app rprev => exact HasType.conv (ih hr ht (.app rprev)) cv hk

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

private theorem selected_reduces_head (s t : Term) :
    Subject.Steps (.app (.app K s) t) s := by
  change Subject.Steps (.app (.app (.lam (.lam (.var 1))) s) t) s
  apply Subject.Steps.cons (.left (.beta _ _))
  have eq0 : Subject.inst (Term.lam (Term.var 1)) s =
      Term.lam (Subject.rename Nat.succ s) := by
    rfl
  rw [eq0]
  apply Subject.Steps.cons (.beta _ _)
  rw [inst_rename]
  exact .refl _

private theorem steps_apps (h : Subject.Steps f u) (vs : List Term) :
    Subject.Steps (apps f vs) (apps u vs) := by
  induction vs generalizing f u with
  | nil => exact h
  | cons v vs ih =>
    simp only [apps, List.foldl_cons]
    exact ih (h.under_app (.refl _))

private theorem selected_reduces (s t : Term) (vs : List Term) :
    Subject.Steps (apps (.app (.app K s) t) vs) (apps s vs) :=
  steps_apps (selected_reduces_head s t) vs

end FrontierResearch.Lowering.SpliceOmega
