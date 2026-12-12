import FrontierResearch.Lowering.OpenHeadSource

/-! Move trailing applications inside the head lambda. We need the
source implication in Fω and the reverse implication in F₁. -/
namespace FrontierResearch.Lowering.CriticalSpine

open Problem5 Problem5.Omega Subject CriticalDemands SubjectPreservation
open SingleRedex FixedOperator LinearExpansion PolymorphicExpansion

/-- All trailing arguments pass under x, so their free indices must shift. -/
def inside (b : Term) (vs : List Term) : Term :=
  Splice.apps b (vs.map (rename Nat.succ))

private theorem snoc (b : Term) (vs : List Term) (v : Term) :
    inside b (vs ++ [v]) = .app (inside b vs) (rename Nat.succ v) := by
  simp [inside, Splice.apps, List.foldl_append]

theorem contract (b u : Term) (vs : List Term) :
    inst (inside b vs) u = Splice.apps (inst b u) vs := by
  induction vs generalizing b with
  | nil => rfl
  | cons v vs ih =>
    have unshift : subst (one u) (rename Nat.succ v) = v := by
      rw [TermCandidates.subst_rename]
      exact (VariableSpine.subst_vars v id).trans (rename_id v)
    change inst (inside (.app b (rename Nat.succ v)) vs) u =
      Splice.apps (.app (inst b u) v) vs
    rw [ih]
    simp only [inst, subst, unshift]

private abbrev Valid (d : List Kind) (g : List Ty) :=
  ∀ t ∈ g, HasKind d t .star

private theorem shifted (h : HasType d g v a) (p : Ty) :
    HasType d (p :: g) (rename Nat.succ v) a := by
  apply SpliceOmega.typing_rename h
  intro i t look
  simpa using look

private theorem body (wf : Valid d g) (op : HasType d g (.lam b) (.arr a t)) :
    HasType d (a :: g) b t :=
  IdentityLookup.body_at_arrow op wf (LocalTrace.left (LocalKinding.proper op))
    (LocalTrace.right (LocalKinding.proper op))

private theorem byLast {motive : List Term → Prop} (vs : List Term)
    (nil : motive []) (snoc : ∀ ws v, motive ws → motive (ws ++ [v])) : motive vs := by
  suffices ∀ ws : List Term, motive ws.reverse by simpa using this vs.reverse
  intro ws
  induction ws with
  | nil => exact nil
  | cons v ws ih => simpa only [List.reverse_cons] using snoc _ v ih

/-- At an arrow, the result operations can be replayed under the new binder. -/
private theorem source_arrow (wf : Valid d g)
    (h : HasType d g (Splice.apps (.app (.lam b) u) vs) (.arr a t)) :
    ∃ p, HasType d g u p ∧ HasType d (p :: g) (inside b vs) (.arr a t) := by
  induction vs using byLast generalizing a t with
  | nil =>
    obtain ⟨p,r,op,arg,read⟩ := ApplicationResultRead.at_arrow.mp h
    exact ⟨p,arg,SharedLookup.applyUse (LookupNormalForm.of_hasType read rfl rfl) (body wf op)⟩
  | snoc vs v ih =>
    have hv : HasType d g (.app (Splice.apps (.app (.lam b) u) vs) v) (.arr a t) := by
      simpa [Splice.apps, List.foldl_append] using h
    obtain ⟨q,r,op,arg,read⟩ := ApplicationResultRead.at_arrow.mp hv
    obtain ⟨p,hu,hb⟩ := ih op
    rw [snoc]
    exact ⟨p,hu,SharedLookup.applyUse (LookupNormalForm.of_hasType read rfl rfl)
      (.app hb (shifted arg p))⟩

/-- The outermost result may change. No other application loses its result operations. -/
theorem source (h : Omega.Typable (Splice.apps (.app (.lam b) u) vs)) :
    Omega.Typable (.app (.lam (inside b vs)) u) := by
  rcases List.eq_nil_or_concat vs with rfl | ⟨ws,v,rfl⟩
  · exact h
  obtain ⟨d,g,t,wf,ht⟩ := h
  have hv : HasType d g (.app (Splice.apps (.app (.lam b) u) ws) v) t := by
    simpa [List.concat_eq_append, Splice.apps, List.foldl_append] using ht
  obtain ⟨q,r,op,arg⟩ := ApplicationResultRead.operands hv
  obtain ⟨p,hu,hb⟩ := source_arrow wf op
  rw [List.concat_eq_append, snoc]
  exact ⟨d,g,r,wf,.app (.lam (LocalKinding.proper hu) (.app hb (shifted arg p))) hu⟩

private theorem contexts (n : Nat) : WellFormed d (context n) :=
  fun _ h => (List.mem_replicate.mp h).2 ▸ F1.HasKind.all (.var rfl)

private theorem shift {k : Kind} (h : F1.HasType d g m p) :
    F1.HasType (k :: d) (g.map (Ty.rename Nat.succ)) m (p.rename Nat.succ) := by
  have up := F1Abstraction.type_subst (e := k :: d)
    (s := fun i => .var (Nat.succ i)) h (by intro i k look _; exact .var look)
  have rename : Ty.subst (fun i => .var (Nat.succ i)) = Ty.rename Nat.succ :=
    funext fun t => ConversionNormal.substVarRename t Nat.succ
  rwa [rename] at up

private theorem outside (h : F1.HasType d g m t) (eqg : g = p :: G)
    (hu : F1.HasType d G u p) :
    ∀ vs, m = inside b vs → F1.HasType d G (Splice.apps (.app (.lam b) u) vs) t := by
  have base {d G m t p} (arg : F1.HasType d G u p) (hb : F1.HasType d (p :: G) m t) :
      F1.HasType d G (.app (.lam m) u) t :=
    .app (.lam (F1.Boundary.typing_is_proper arg) hb) arg
  induction h generalizing G p with
  | var look kind =>
    intro vs eq
    subst eqg
    rcases List.eq_nil_or_concat vs with rfl | ⟨ws,v,rfl⟩
    · change Term.var _ = b at eq
      subst b
      exact base hu (.var look kind)
    · rw [List.concat_eq_append,snoc] at eq
      contradiction
  | lam ka h _ =>
    intro vs eq
    subst eqg
    rcases List.eq_nil_or_concat vs with rfl | ⟨ws,v,rfl⟩
    · change Term.lam _ = b at eq
      subst b
      exact base hu (.lam ka h)
    · rw [List.concat_eq_append,snoc] at eq
      contradiction
  | @app d g f a t v hf hv ih _ =>
    intro vs eq
    subst eqg
    rcases List.eq_nil_or_concat vs with rfl | ⟨ws,w,rfl⟩
    · change Term.app f v = b at eq
      subst b
      exact base hu (.app hf hv)
    rw [List.concat_eq_append,snoc] at eq
    obtain ⟨rfl,rfl⟩ := Term.app.inj eq
    have arg : F1.HasType d G w a := drop_head hv
    simpa [List.concat_eq_append,Splice.apps,List.foldl_append] using
      F1.HasType.app (ih rfl hu ws rfl) arg
  | gen _ ih =>
    intro vs eq
    subst eqg
    exact .gen (ih rfl (shift hu) vs eq)
  | inst _ kind ih => exact fun vs eq => .inst (ih eqg hu vs eq) kind
  | conv _ cv kind ih => exact fun vs eq => .conv (ih eqg hu vs eq) cv kind

/-- Reflect the exact judgment through any trailing spine, even if
the shared argument uses open term or type variables. -/
theorem reflect_exact (h : F1.HasType d g (.app (.lam (inside b vs)) u) t) :
    F1.HasType d g (Splice.apps (.app (.lam b) u) vs) t := by
  generalize eq : Term.app (.lam (inside b vs)) u = m at h
  induction h with
  | var | lam => cases eq
  | app op arg _ _ =>
    cases eq
    obtain ⟨p,r,hb,dom,cod⟩ := F1Abstraction.arrow_view op
    have hu := F1.HasType.conv arg dom (F1.conv_wellKinded dom).2
    exact .conv (outside hb rfl hu vs rfl) cod (F1.conv_wellKinded cod).2
  | gen _ ih => exact .gen (ih eq)
  | inst _ k ih => exact .inst (ih eq) k
  | conv _ cv k ih => exact .conv (ih eq) cv k

/-- Moving the arguments cannot turn an F₁ failure into a success. -/
theorem reflect (h : F1.Typable (.app (.lam (inside b vs)) u)) :
    F1.Typable (Splice.apps (.app (.lam b) u) vs) := by
  obtain ⟨d,g,t,first,wf,ht⟩ := h
  exact ⟨d,g,t,first,wf,reflect_exact ht⟩

private theorem only_body (r : Reads n b u d vs t xs) (eq : vs = []) :
    BodyReads n u d [] b t xs := by
  induction r with
  | root r => exact r
  | app => simp at eq
  | gen _ ih => exact .gen (ih eq)
  | inst _ k ih => exact .inst (ih eq) k
  | conv _ cv k ih => exact .conv (ih eq) cv k

/-- The open body alone is typable. Its free x can answer any request.
There is no claim that u has the type given to x here. -/
theorem body_of_contractum (low : F1.Typable (inst b u)) : F1.Typable b := by
  let n := freeWidth (inst b u)
  obtain ⟨t,h⟩ := CriticalHead.common_context (n := n) low (Nat.le_refl _)
  obtain ⟨xs,r⟩ := requests_of_reduct (vs := []) (b := b) (u := u) h
  obtain ⟨_,each,replay⟩ := (only_body r rfl).result trivial
  have kb : F1.HasKind [] FreeHeadLowering.bottom .star := .all (.var rfl)
  have hb := replay kb (fun a ha => F1.HasType.inst (.var rfl kb)
    (F1.Boundary.typing_is_proper (each a ha)))
  exact ⟨[],context (n+1),t,trivial,contexts _,by simpa [context,List.replicate_succ] using hb⟩

private theorem mapSteps (path : Steps m n) (r : Nat → Nat) :
    Steps (rename r m) (rename r n) := by
  induction path with
  | refl => exact .refl _
  | cons step _ ih =>
    apply Steps.cons _ ih
    simpa only [VariableSpine.subst_vars] using
      TermCandidates.subst_step step (fun i => .var (r i))

private theorem allCopies (b : Term) {s t : Nat → Term} (h : ∀ i, Steps (s i) (t i)) :
    Steps (subst s b) (subst t b) := by
  induction b generalizing s t with
  | var => exact h _
  | app _ _ f v => exact (f h).under_app (v h)
  | lam _ ih =>
    apply (ih (s := lift s) (t := lift t) _).under_lam
    intro i
    cases i with
    | zero => exact .refl _
    | succ j => exact mapSteps (h j) Nat.succ

private theorem after (h : F1.Typable m) (path : Steps m n) : F1.Typable n := by
  obtain ⟨d,g,t,first,wf,ht⟩ := h
  exact ⟨d,g,t,first,wf,typing_steps ht wf path⟩

private theorem afterSource (h : Omega.Typable m) (s : Step m n) : Omega.Typable n := by
  obtain ⟨d,g,t,wf,ht⟩ := h
  exact ⟨d,g,t,wf,SpliceOmega.typing_steps ht wf (.cons s (.refl _))⟩

private theorem descend (acc : Acc CriticalHead.Below m) (high : Omega.Typable m)
    (bad : ¬ F1.Typable m) (eq : m = .app (.lam b) u)
    (arg : F1.Typable u) (done : F1.Typable (inst b u)) :
    ∃ c v, CriticalHead.Critical (.app (.lam c) v) := by
  induction acc generalizing b u with
  | intro m _ ih =>
    subst m
    classical
    by_cases all : ∀ z, CriticalHead.Below z (.app (.lam b) u) → F1.Typable z
    · exact ⟨b,u,high,bad,all⟩
    obtain ⟨z,fail⟩ := Classical.not_forall.mp all
    have below : CriticalHead.Below z (.app (.lam b) u) := by
      apply Classical.byContradiction
      intro no
      exact fail (fun e => (no e).elim)
    have bad' : ¬ F1.Typable z := fun hz => fail (fun _ => hz)
    cases below with
    | function => exact (bad' (CriticalHead.lambda_of_body (body_of_contractum done))).elim
    | argument => exact (bad' arg).elim
    | step s =>
      have next := @ih _ (.step s)
      have hs := afterSource high s
      cases s with
      | beta => exact (bad' done).elim
      | left s =>
        cases s with
        | lam change =>
          exact next hs bad' rfl arg (after done (.cons (TermCandidates.subst_step change (one u)) (.refl _)))
      | right s =>
        refine next hs bad' rfl (after arg (.cons s (.refl _))) (after done (allCopies b ?_))
        intro i
        cases i with
        | zero => exact .cons s (.refl _)
        | succ => exact .refl _

/-- No trailing applications are needed in a critical witness. Moving
them can create new redexes, so choose a critical descendant afterwards. -/
theorem root (failure : ∃ m, Omega.Typable m ∧ ¬ F1.Typable m) :
    ∃ b u, CriticalHead.Critical (.app (.lam b) u) := by
  obtain ⟨b,u,vs,_,c⟩ := CriticalHead.exists_critical_head failure
  have high := source c.source
  have done : F1.Typable (inst (inside b vs) u) := by
    rw [contract]
    exact c.smaller _ (.step (CriticalHead.beta_spine (.beta b u) vs))
  apply descend _ high (fun low => c.fails (reflect low)) rfl c.operand done
  obtain ⟨_,_,_,wf,ht⟩ := high
  exact CriticalHead.accessible (OmegaNormalization.strong ht wf)

/-- One root expansion with an independently typable argument suffices. -/
theorem collapse_iff :
    (∀ m, Omega.Typable m → F1.Typable m) ↔
    ∀ b u, Omega.Typable (.app (.lam b) u) → F1.Typable u → F1.Typable (inst b u) →
      F1.Typable (.app (.lam b) u) := by
  constructor
  · exact fun all _ _ high _ _ => all _ high
  · intro solve m high
    apply Classical.byContradiction
    intro bad
    obtain ⟨b,u,c⟩ := root ⟨m,high,bad⟩
    exact c.fails (solve b u c.source (c.smaller _ .argument) (c.smaller _ (.step (.beta b u))))

end FrontierResearch.Lowering.CriticalSpine
