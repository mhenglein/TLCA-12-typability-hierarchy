import FrontierResearch.Lowering.OmegaNormalization
import FrontierResearch.Lowering.SplitErasure
import FrontierResearch.Lowering.TwoUseTest

/-! Reductions and proper subterms of a possible separator. At the outer
head, all free variables can receive the same polymorphic bottom type.
This lets two independently typable open terms share the same context. -/
namespace FrontierResearch.Lowering.CriticalHead
open Problem5 Problem5.Omega Subject SingleRedex FixedOperator FixedResultReduction
open LinearExpansion PolymorphicExpansion SubjectPreservation

private abbrev bot : Ty := .all .star (.var 0)
private abbrev env (n : Nat) := List.replicate n bot
private theorem bot_kind : F1.HasKind d bot .star := .all (.var rfl)
@[simp] private theorem bot_shift : bot.rename Nat.succ = bot := rfl
private theorem env_wf (n : Nat) : WellFormed d (env n) := by
  intro t ht
  exact (List.mem_replicate.mp ht).2 ▸ bot_kind

private theorem close_kinds (h : F1.HasType d (env n) m t) (first : F1.FirstContext d) :
    ∃ a, F1.HasType [] (env n) m a := by
  induction d generalizing t with
  | nil => exact ⟨_,h⟩
  | cons q d ih =>
    letI : F1.FirstKind q := first.1
    apply ih (t := Ty.all q t) _ first.2
    apply F1.HasType.gen
    simpa [env] using h

/-- Independently typable open terms can share the empty kind context and a
bottom declaration for every free term variable. Their result types may differ. -/
theorem common_context (typed : F1.Typable m) (scope : freeWidth m ≤ n) :
    ∃ a, F1.HasType [] (env n) m a := by
  obtain ⟨d,g,t,first,wf,h⟩ := typed
  have cut := take_context h scope
  have cutwf : WellFormed d (g.take n) := fun a ha => wf a (List.mem_of_mem_take ha)
  have sub : TypedSub d (g.take n) (env n) (fun i => Term.var (id i)) := by
    intro i a look
    have fit : i < n := Nat.lt_of_lt_of_le (List.getElem?_eq_some_iff.mp look).1 (List.length_take_le ..)
    have atBot : (env n)[i]? = some bot := by simp [env,fit]
    exact .inst (.var atBot bot_kind) (cutwf a (List.mem_of_getElem? look))
  have h' := typing_subst cut cutwf sub
  rw [VariableSpine.subst_vars,rename_id] at h'
  exact close_kinds h' first

theorem empty_to_kinds (h : F1.HasType [] (env n) m a) : F1.HasType d (env n) m a := by
  have here := F1Abstraction.type_subst (e := d) (s := Ty.var) h (by simp)
  simpa [ConversionCore.tyIdentity] using here

theorem lambda_of_body (h : F1.Typable b) : F1.Typable (.lam b) := by
  obtain ⟨t, body⟩ := common_context h (n := freeWidth b + 1) (by omega)
  exact ⟨[],env (freeWidth b),.arr bot t,trivial,env_wf _,.lam bot_kind body⟩

/-- The hole is always in the operator of an application. No term binder
lies between it and the outer context. Implicit type rules can still occur. -/
private inductive HeadChange (old new : Term) : Term → Term → Prop where
  | here : HeadChange old new old new
  | app : HeadChange old new f g → HeadChange old new (.app f u) (.app g u)

private theorem HeadChange.spine (vs : List Term) (h : HeadChange old new m n) :
    HeadChange old new (Splice.apps m vs) (Splice.apps n vs) := by
  induction vs generalizing m n with
  | nil => exact h
  | cons u vs ih => exact ih h.app

private theorem at_head (h : F1.HasType d g m t) (eg : g = env n)
    (changeHead : HeadChange old new m m')
    (restore : ∀ {d t}, F1.HasType d (env n) old t → F1.HasType d (env n) new t) :
    F1.HasType d g m' t := by
  have atRoot {d g t} (eq : g = env n) (x : F1.HasType d g old t) : F1.HasType d g new t := by
    subst g; exact restore x
  induction h generalizing m' with
  | var look kind => cases changeHead; exact atRoot eg (.var look kind)
  | lam kind typed ih => cases changeHead; exact atRoot eg (.lam kind typed)
  | app op arg ih _ =>
    cases changeHead with
    | here => exact atRoot eg (.app op arg)
    | app sub => exact .app (ih eg sub) arg
  | gen typed ih =>
    apply F1.HasType.gen
    apply ih _ changeHead
    simp [eg,env]
  | inst _ kind ih => exact .inst (ih eg changeHead) kind
  | conv _ eq kind ih => exact .conv (ih eg changeHead) eq kind

/-- Restore a head at every kind context and result to restore the whole trailing spine. -/
theorem restore_spine (xs : List Term)
    (restore : ∀ {d t}, F1.HasType d (List.replicate n FreeHeadLowering.bottom) old t →
      F1.HasType d (List.replicate n FreeHeadLowering.bottom) new t)
    (h : F1.HasType d (List.replicate n FreeHeadLowering.bottom) (Splice.apps old xs) t) :
    F1.HasType d (List.replicate n FreeHeadLowering.bottom) (Splice.apps new xs) t :=
  at_head h rfl (HeadChange.here.spine xs) restore

/-- At the head of a term a discarded operand may be open. Its free
variables can be retyped in a common context with the surviving application. -/
theorem head_erasure (unused : occurrences 0 b = 0) (payload : F1.Typable u)
    (live : F1.Typable (Splice.apps (inst b u) vs)) :
    F1.Typable (Splice.apps (.app (.lam b) u) vs) := by
  let n := max (freeWidth u) (freeWidth (Splice.apps (inst b u) vs))
  obtain ⟨a,hu⟩ := common_context (n := n) payload (Nat.le_max_left ..)
  obtain ⟨t,ht⟩ := common_context (n := n) live (Nat.le_max_right ..)
  refine ⟨[],env n,t,trivial,env_wf _,at_head ht rfl (HeadChange.here.spine vs) ?_⟩
  intro d z h
  have arg : F1.HasType d (env n) u a := empty_to_kinds hu
  have body : F1.HasType d (env n) (subst (eraseSub 0 u) b) z := by
    simpa [eraseSub_zero,inst] using h
  exact .app (.lam (F1.Boundary.typing_is_proper arg) (PolymorphicExpansion.unused body unused a)) arg

inductive Below : Term → Term → Prop where
  | step : Step m n → Below n m
  | body : Below m (.lam m)
  | function : Below f (.app f u)
  | argument : Below u (.app f u)

private theorem below_of_steps (m : Term) (smaller : ∀ n, Step m n → Acc Below n) :
    Acc Below m := by
  induction m with
  | var i =>
    apply Acc.intro
    intro n sub
    cases sub with | step s => cases s
  | lam b ih =>
    apply Acc.intro
    intro n sub
    cases sub with
    | step s => exact smaller _ s
    | body => exact ih (fun z s => (smaller (.lam z) (.lam s)).inv .body)
  | app f u ihf ihu =>
    apply Acc.intro
    intro n sub
    cases sub with
    | step s => exact smaller _ s
    | function => exact ihf (fun z s => (smaller (.app z u) (.left s)).inv .function)
    | argument => exact ihu (fun z s => (smaller (.app f z) (.right s)).inv .argument)

/-- Descending into subterms as well as contracting beta-redexes preserves
well-foundedness. This uses full strong normalization, including under binders. -/
theorem accessible (h : TermCandidates.Strong m) : Acc Below m := by
  induction h with | intro m _ ih => exact below_of_steps m ih

private theorem Below.source (sub : Below n m) (typed : Omega.Typable m) : Omega.Typable n := by
  cases sub with
  | step s =>
    obtain ⟨d,g,t,wf,h⟩ := typed
    exact ⟨d,g,t,wf,SpliceOmega.typing_steps h wf (.cons s (.refl _))⟩
  | body => exact SmallestWitness.omega_child_typable typed (.lam .here)
  | function => exact SmallestWitness.omega_child_typable typed (.left .here)
  | argument => exact SmallestWitness.omega_child_typable typed (.right .here)

private theorem Below.first (sub : Below n m) (typed : F1.Typable m) : F1.Typable n := by
  cases sub with
  | step s =>
    obtain ⟨d,g,t,ctx,wf,h⟩ := typed
    exact ⟨d,g,t,ctx,wf,typing_step h wf s⟩
  | body => exact body_typable typed
  | function => exact function_typable typed
  | argument => exact argument_typable typed

structure Critical (m : Term) : Prop where
  source : Omega.Typable m
  fails : ¬ F1.Typable m
  smaller : ∀ n, Below n m → F1.Typable n

private theorem find_critical (accessible : Acc Below m) (typed : Omega.Typable m) (bad : ¬ F1.Typable m) :
    ∃ n, Critical n := by
  induction accessible with
  | intro m _ ih =>
    classical
    by_cases all : ∀ n, Below n m → F1.Typable n
    · exact ⟨m,typed,bad,all⟩
    · obtain ⟨n,fail⟩ := Classical.not_forall.mp all
      by_cases below : Below n m
      · exact ih n below (below.source typed) (fun good => fail (fun _ => good))
      · exact (fail (fun b => (below b).elim)).elim

private def Good (m : Term) := ∀ n, Below n m → F1.Typable n

/-- At a critical program all arguments in a head spine already have typings.
The same property holds inside its head, through any number of outer calls. -/
private theorem spine_good (vs : List Term) (good : Good (Splice.apps f vs)) :
    Good f ∧ ∀ v ∈ vs, F1.Typable v := by
  induction vs generalizing f with
  | nil => exact ⟨good,by simp⟩
  | cons u us ih =>
    obtain ⟨atApp,tail⟩ := ih (f := .app f u) good
    exact ⟨fun n e => e.first (atApp f .function),List.forall_mem_cons.mpr ⟨atApp u .argument,tail⟩⟩

private theorem spine_width (f : Term) (vs : List Term) :
    freeWidth f ≤ freeWidth (Splice.apps f vs) ∧
    ∀ v ∈ vs, freeWidth v ≤ freeWidth (Splice.apps f vs) := by
  induction vs generalizing f with
  | nil => exact ⟨Nat.le_refl _,by simp⟩
  | cons u us ih =>
    obtain ⟨w,tail⟩ := ih (.app f u)
    exact ⟨Nat.le_trans (Nat.le_max_left ..) w,
      List.forall_mem_cons.mpr ⟨Nat.le_trans (Nat.le_max_right ..) w,tail⟩⟩

private theorem many_args (vs : List Term)
    (head : ∀ t, F1.HasKind [] t .star → F1.HasType [] (env n) f t)
    (args : ∀ u ∈ vs, ∃ a, F1.HasType [] (env n) u a) :
    ∀ t, F1.HasKind [] t .star → F1.HasType [] (env n) (Splice.apps f vs) t := by
  induction vs generalizing f with
  | nil => exact head
  | cons u us ih =>
    obtain ⟨a,hu⟩ := args u List.mem_cons_self
    exact ih (f := .app f u) (fun t kt => .app (head _ (.arr (F1.Boundary.typing_is_proper hu) kt)) hu)
      (fun v hv => args v (List.mem_cons_of_mem _ hv))

private theorem free_spine_bottom (i : Nat) (vs : List Term) (args : ∀ u ∈ vs, F1.Typable u)
    (fit : freeWidth (Splice.apps (.var i) vs) ≤ n) :
    F1.HasType [] (env n) (Splice.apps (.var i) vs) bot := by
  obtain ⟨head,ws⟩ := spine_width (.var i) vs
  have hi : i < n := Nat.le_trans head fit
  have look : (env n)[i]? = some bot := by simp [env,hi]
  have atAll (t) (kt : F1.HasKind [] t .star) : F1.HasType [] (env n) (.var i) t :=
    .inst (.var look bot_kind) kt
  exact many_args vs atAll (fun v hv => common_context (args v hv) (Nat.le_trans (ws v hv) fit)) bot bot_kind

theorem free_spine (i : Nat) (vs : List Term) (args : ∀ u ∈ vs, F1.Typable u) :
    F1.Typable (Splice.apps (.var i) vs) :=
  ⟨[],_,bot,trivial,env_wf _,free_spine_bottom i vs args (Nat.le_refl _)⟩

/-- A typable term headed by a free variable can take the bottom declaration. -/
theorem free_spine_at_bottom (good : F1.Typable (Splice.apps (.var i) vs))
    (fit : freeWidth (Splice.apps (.var i) vs) ≤ n) :
    F1.HasType [] (List.replicate n FreeHeadLowering.bottom)
      (Splice.apps (.var i) vs) FreeHeadLowering.bottom :=
  free_spine_bottom i vs (spine_good vs (fun _ sub => sub.first good)).2 fit

/-- The operand of a typable head redex has some first-order typing. -/
theorem operand_typable (good : F1.Typable (Splice.apps (.app (.lam b) u) vs)) : F1.Typable u :=
  (spine_good vs (fun _ sub => sub.first good)).1 _ .argument

/-- The argument of the leading redex is always a strict subterm. -/
theorem Critical.operand (c : Critical (Splice.apps (.app (.lam b) u) vs)) : F1.Typable u :=
  (spine_good vs c.smaller).1 u .argument

private inductive Head : Term → Type where
  | lam (b : Term) : Head (.lam b)
  | var (i : Nat) (vs : List Term) : Head (Splice.apps (.var i) vs)
  | redex (b u : Term) (vs : List Term) : Head (Splice.apps (.app (.lam b) u) vs)

private def head : (m : Term) → Head m
  | .var i => .var i []
  | .lam b => .lam b
  | .app f u =>
    match head f with
    | .lam b => .redex b u []
    | .var i vs => by simpa [Splice.apps,List.foldl_append] using Head.var i (vs ++ [u])
    | .redex b x vs => by simpa [Splice.apps,List.foldl_append] using Head.redex b x (vs ++ [u])

/-- Every raw term is a lambda, a variable spine, or a head redex with
zero or more trailing arguments. These cases do not use a typing judgment. -/
theorem head_cases (m : Term) :
    (∃ b, m = .lam b) ∨ (∃ i vs, m = Splice.apps (.var i) vs) ∨
    ∃ b u vs, m = Splice.apps (.app (.lam b) u) vs := by
  cases head m with
  | lam b => exact .inl ⟨b,rfl⟩
  | var i vs => exact .inr (.inl ⟨i,vs,rfl⟩)
  | redex b u vs => exact .inr (.inr ⟨b,u,vs,rfl⟩)

theorem beta_spine (step : Step m n) (vs : List Term) : Step (Splice.apps m vs) (Splice.apps n vs) := by
  induction vs generalizing m n with
  | nil => exact step
  | cons _ _ ih => exact ih (.left step)

private theorem linear_spine (step : LinearStep m n) (vs : List Term) :
    LinearStep (Splice.apps m vs) (Splice.apps n vs) := by
  induction vs generalizing m n with
  | nil => exact step
  | cons _ _ ih => exact ih (.left step)

/-- Such a counterexample must start with a duplicating head contraction.
Its discarded argument, if the head were erasing, could even be open. -/
theorem Critical.head_redex (h : Critical m) :
    ∃ b u vs, m = Splice.apps (.app (.lam b) u) vs ∧ 2 ≤ occurrences 0 b := by
  cases head m with
  | lam b => exact (h.fails (lambda_of_body (h.smaller _ .body))).elim
  | var i vs => exact (h.fails (free_spine i vs (spine_good vs h.smaller).2)).elim
  | redex b u vs =>
    refine ⟨b,u,vs,rfl,?_⟩
    have step := beta_spine (Step.beta b u) vs
    have low := h.smaller _ (.step step)
    have payload := (spine_good vs h.smaller).1 u .argument
    by_cases none : occurrences 0 b = 0
    · exact (h.fails (head_erasure none payload low)).elim
    by_cases once : occurrences 0 b = 1
    · obtain ⟨d,g,t,ctx,wf,ht⟩ := low
      exact (h.fails ⟨d,g,t,ctx,wf,reverse_step (linear_spine (.beta b u once) vs) ht wf⟩).elim
    omega

/-- Every nonempty path of beta reductions from a critical subject has an
F₁-typable endpoint at the unchanged raw reduct. -/
theorem Critical.after_steps (h : Critical m) (first : Step m n) (rest : Steps n z) : F1.Typable z := by
  obtain ⟨d,g,t,ctx,wf,ht⟩ := h.smaller _ (.step first)
  exact ⟨d,g,t,ctx,wf,typing_steps ht wf rest⟩

/-- Every strict syntactic subterm already has some F₁ typing. -/
theorem Critical.subterm (h : Critical m) (one : Below n m) (deeper : SmallestWitness.Descendant z n) :
    F1.Typable z := by
  apply SmallestWitness.first_descendant deeper (h.smaller _ one)


/-- If collapse fails, it already fails at a duplicating head redex. All
one-step reducts and immediate subterms of that redex with its spine are
typable. The witness may have free variables. -/
theorem exists_critical_head (counter : ∃ m, Omega.Typable m ∧ ¬ F1.Typable m) :
    ∃ b u vs, 2 ≤ occurrences 0 b ∧ Critical (Splice.apps (.app (.lam b) u) vs) := by
  obtain ⟨m,source,bad⟩ := counter
  obtain ⟨d,g,t,wf,h⟩ := source
  obtain ⟨z,hz⟩ := find_critical (accessible (OmegaNormalization.strong h wf)) ⟨d,g,t,wf,h⟩ bad
  obtain ⟨b,u,vs,rfl,count⟩ := hz.head_redex
  exact ⟨b,u,vs,count,hz⟩

/-- It suffices to reverse a duplicating head contraction at a term whose
proper pieces already admit some F₁ typing. No shared declaration is assumed. -/
theorem collapse_iff_duplicating_heads :
    (∀ m, Omega.Typable m → F1.Typable m) ↔
      ∀ b u vs, 2 ≤ occurrences 0 b → Omega.Typable (Splice.apps (.app (.lam b) u) vs) →
        (∀ n, Below n (Splice.apps (.app (.lam b) u) vs) → F1.Typable n) →
        F1.Typable (Splice.apps (.app (.lam b) u) vs) := by
  constructor
  · exact fun all _ _ _ _ source _ => all _ source
  · intro solve m source
    classical
    apply Classical.byContradiction
    intro bad
    obtain ⟨b,u,vs,count,h⟩ := exists_critical_head ⟨m,source,bad⟩
    exact h.fails (solve b u vs count h.source h.smaller)

/-- Every member of the old wrapper family is excluded as a critical head. -/
theorem fixed_test_never_critical (n : Nat) (p : Term) : ¬ Critical (TwoUseTest.test n p) := by
  intro c
  have endpoint {m z : Term} (h : Critical m) (path : Steps m z)
      (different : m ≠ z) : F1.Typable z := by
    cases path with
    | refl => exact (different rfl).elim
    | cons first rest => exact h.after_steps first rest
  have diff : TwoUseTest.test n p ≠ .app p ObserverVariable.K := by
    intro same
    have impossible : Term.identity = Term.kestrel := (Term.app.inj same).2
    cases impossible
  obtain ⟨d,g,t,ctx,wf,good⟩ := endpoint c (TwoUseTest.exposes n p) diff
  exact c.fails ⟨d,g,t,ctx,wf,(TwoUseTest.exact_test_iff n wf).mpr good⟩

end FrontierResearch.Lowering.CriticalHead
