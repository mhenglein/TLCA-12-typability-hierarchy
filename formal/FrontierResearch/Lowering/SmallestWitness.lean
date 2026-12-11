import FrontierResearch.Lowering.LinearNormal
import FrontierResearch.Lowering.SingleRedex
import FrontierResearch.Lowering.SpliceOmega
import FrontierResearch.Lowering.PolymorphicExpansion
import FrontierResearch.Lowering.SingleUseReduction

/-! #70: a minimal-counterexample reduction principle.

The raw term is allowed to be open.  The size used here is the number of
lambda and application constructors, so variable indices do not affect the
minimality argument.  The two exclusion theorems use exact-context
expansion: #68 handles single-use redexes, and the closed-erasure proof below
builds the corresponding unused-binder expansion from `unused`.
-/
namespace FrontierResearch.Lowering.SmallestWitness

open Problem5 Problem5.Omega
open Subject SingleRedex FixedOperator RelevantSupport
open LinearNormal LinearExpansion SubjectPreservation
open ProducersSyntax

/-! ## Counterexamples and their least size -/

/-- A raw term which witnesses the possible failure of TLCA #12. -/
def Bad (m : Term) : Prop := Omega.Typable m ∧ ¬ F1.Typable m

/-- The second conjunct chooses a least counterexample by syntax size. -/
def MinimalBad (m : Term) : Prop :=
  Bad m ∧ ∀ n, Bad n → constructors m ≤ constructors n

theorem exists_minimal_bad (h : ∃ m, Bad m) : ∃ m, MinimalBad m := by
  classical
  let p : Nat → Prop := fun n => ∃ m, Bad m ∧ constructors m = n
  have hex : ∃ n, p n := by
    rcases h with ⟨m, hm⟩
    exact ⟨constructors m, m, hm, rfl⟩
  have auxiliary : ∀ n, p n → ∃ k, p k ∧ ∀ j, p j → k ≤ j := by
    intro n
    refine Nat.strongRecOn n ?_
    intro n ih hn
    by_cases smaller : ∃ k, k < n ∧ p k
    · obtain ⟨k, hk, hpk⟩ := smaller
      exact ih k hk hpk
    · refine ⟨n, hn, ?_⟩
      intro j hj
      by_cases hnj : n ≤ j
      · exact hnj
      · have hjn : j < n := Nat.lt_of_not_ge hnj
        exact False.elim (smaller ⟨j, hjn, hj⟩)
  obtain ⟨n, hn⟩ := hex
  obtain ⟨k, hk, hmin⟩ := auxiliary n hn
  rcases hk with ⟨m, hm, hsize⟩
  refine ⟨m, hm, ?_⟩
  intro j hj
  have pj : p (constructors j) := ⟨j, hj, rfl⟩
  have hle := hmin (constructors j) pj
  simpa [hsize] using hle

theorem exists_minimal_bad_of_not_collapse
    (h : ¬ (∀ m, Omega.Typable m → F1.Typable m)) :
    ∃ m, MinimalBad m := by
  have hex : ∃ m, Bad m := by
    by_cases witness : ∃ m, Bad m
    · exact witness
    · exfalso
      apply h
      intro m hm
      by_cases first : F1.Typable m
      · exact first
      · exact False.elim (witness ⟨m, hm, first⟩)
  exact exists_minimal_bad hex

/-! A failure of collapse is therefore equivalent to the existence of a
constructor-minimal bad term.  This is an actual equivalence, not merely a
choice of a convenient witness. -/
theorem collapse_iff_no_minimal_bad :
    (∀ m, Omega.Typable m → F1.Typable m) ↔
      ¬ ∃ m, MinimalBad m := by
  constructor
  · intro all bad
    rcases bad with ⟨m, minimal⟩
    exact minimal.1.2 (all m minimal.1.1)
  · intro no_minimal m source
    by_cases first : F1.Typable m
    · exact first
    · have not_collapse :
          ¬ (∀ n, Omega.Typable n → F1.Typable n) := by
        intro all
        exact first (all m source)
      obtain ⟨n, minimal⟩ := exists_minimal_bad_of_not_collapse not_collapse
      exact False.elim (no_minimal ⟨n, minimal⟩)

/-! ## Constructor accounting for contextual beta steps -/

private theorem omega_step (h : Omega.HasType d g m a)
    (wf : ∀ t ∈ g, Omega.HasKind d t .star)
    (step : Subject.Step m n) : Omega.HasType d g n a :=
  SpliceOmega.typing_steps h wf (.cons step (.refl _))

/-! ## Once-used exclusion

The source kind and term contexts are not changed: the only weakening
obligation is the well-formed-context premise needed by the reverse
derivation from #68.
-/

theorem minimal_bad_avoids_once
    {m : Term} (minimal : MinimalBad m) :
    ∀ {n}, ¬ LinearExpansion.LinearStep m n := by
  intro n step
  rcases minimal.1.1 with ⟨d, g, a, source_wf, source⟩
  have reduced_source : Omega.HasType d g n a :=
    omega_step source source_wf (LinearExpansion.subject_step_of_linear step)
  have reduced_bad : Bad n := by
    refine ⟨⟨d, g, a, source_wf, reduced_source⟩, ?_⟩
    intro reduced_first
    rcases reduced_first with ⟨d', g', t, first_ctx, wf, typed⟩
    have restored := PolymorphicExpansion.reverse_step step typed wf
    exact minimal.1.2 ⟨d', g', t, first_ctx, wf, restored⟩
  have le := minimal.2 n reduced_bad
  have decrease : constructors n < constructors m := by
    have exact_size := SingleUseReduction.size_step step
    omega
  omega

/-! ## Closed erasing steps

The relation names the closed operand discarded at one beta redex, including
beneath lambdas and in either part of an application. If the entire term is
source-typable, both the reduct and the discarded operand have source typings.
-/

inductive ErasingStep (v : Term) : Term → Term → Prop where
  | beta (b : Term) (unused : occurrences 0 b = 0) (closed : freeWidth v = 0) :
      ErasingStep v (.app (.lam b) v) (Subject.inst b v)
  | lam : ErasingStep v m n → ErasingStep v (.lam m) (.lam n)
  | left : ErasingStep v f g → ErasingStep v (.app f u) (.app g u)
  | right : ErasingStep v u w → ErasingStep v (.app f u) (.app f w)

/-! A term-subterm witness lets the source derivation expose the discarded
operand without assuming that the whole counterexample is closed. -/
inductive Descendant (u : Term) : Term → Prop where
  | here : Descendant u u
  | lam : Descendant u m → Descendant u (.lam m)
  | left : Descendant u f → Descendant u (.app f v)
  | right : Descendant u v → Descendant u (.app f v)

private theorem erasing_operand_descendant {v m n : Term}
    (e : ErasingStep v m n) : Descendant v m := by
  induction e with
  | beta b unused closed => exact .right .here
  | lam inner ih => exact .lam ih
  | left inner ih => exact .left ih
  | right inner ih => exact .right ih

private theorem omega_child_derivation
    (h : Omega.HasType d g m a)
    (wf : ∀ t ∈ g, Omega.HasKind d t .star)
    (child : Descendant u m) : Omega.Typable u := by
  induction h generalizing u with
  | @var d g i a look hk =>
    cases child with
    | here => exact ⟨_, _, _, wf, .var look hk⟩
  | @lam d a g m b hk hb ih =>
    cases child with
    | here => exact ⟨_, _, _, wf, .lam hk hb⟩
    | lam child =>
      have wfbody : ∀ t ∈ a :: g, Omega.HasKind d t .star := by
        intro t ht
        rcases List.mem_cons.mp ht with rfl | tail
        · exact hk
        · exact wf t tail
      exact ih wfbody child
  | @app d g f a b u hf hu ihf ihu =>
    cases child with
    | here => exact ⟨_, _, _, wf, .app hf hu⟩
    | left child => exact ihf wf child
    | right child => exact ihu wf child
  | @gen k d m b g hb ih =>
    have wfbody : ∀ t ∈ g.map (Ty.rename Nat.succ),
        Omega.HasKind (k :: d) t .star := by
      intro t ht
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp ht
      exact omega_rename (wf a ha) (fun {_ _} look => look)
    exact ih wfbody child
  | inst hb hk ih => exact ih wf child
  | conv hb cv hk ih => exact ih wf child

private theorem omega_child_typable (h : Omega.Typable m)
    (child : Descendant u m) : Omega.Typable u := by
  rcases h with ⟨d, g, a, wf, typed⟩
  exact omega_child_derivation typed wf child

theorem subject_step_of_erasing {v m n : Term} :
    ErasingStep v m n → Subject.Step m n
  | .beta b _ _ => .beta b v
  | .lam h => .lam (subject_step_of_erasing h)
  | .left h => .left (subject_step_of_erasing h)
  | .right h => .right (subject_step_of_erasing h)

/-- Both branches of a closed erasing contraction inherit source typings. -/
theorem erasing_source_parts (step : ErasingStep v m n) (typed : Omega.Typable m) :
    Omega.Typable n ∧ Omega.Typable v := by
  obtain ⟨d,g,t,wf,h⟩ := typed
  exact ⟨⟨d,g,t,wf,SpliceOmega.typing_steps h wf (.cons (subject_step_of_erasing step) (.refl _))⟩,
    omega_child_typable ⟨d,g,t,wf,h⟩ (erasing_operand_descendant step)⟩

theorem erasing_step_size {v m n : Term} (e : ErasingStep v m n) :
    constructors n < constructors m := by
  induction e with
  | beta b unused closed =>
    simp only [constructors_inst, unused, Nat.mul_zero, constructors]
    omega
  | lam inner ih =>
    simp only [constructors]
    omega
  | left inner ih =>
    simp only [constructors]
    omega
  | right inner ih =>
    simp only [constructors]
    omega

theorem erasing_operand_size {v m n : Term} (e : ErasingStep v m n) :
    constructors v < constructors m := by
  induction e with
  | beta b unused closed =>
    simp only [constructors]
    omega
  | lam inner ih =>
    simp only [constructors]
    omega
  | left inner ih =>
    simp only [constructors]
    omega
  | right inner ih =>
    simp only [constructors]
    omega

theorem erasing_operand_closed {v m n : Term}
    (e : ErasingStep v m n) : freeWidth v = 0 := by
  induction e with
  | beta b unused closed => exact closed
  | lam inner ih => exact ih
  | left inner ih => exact ih
  | right inner ih => exact ih

def ClosedFirst (v : Term) : Prop := ∃ a, F1.HasType [] [] v a

private theorem closed_typing_in_context (closedFirst : ClosedFirst v)
    (d : List Kind) (g : List Ty) : ∃ a, F1.HasType d g v a := by
  obtain ⟨a, h⟩ := closedFirst
  have lifted : F1.HasType d [] v a := by
    simpa [ConversionCore.tyIdentity] using F1Abstraction.type_subst h (e := d) (s := Ty.var)
      (fun {_ _} look => by simp at look)
  exact ⟨a, by simpa only [Subject.rename_id] using
    SubjectPreservation.typing_rename lifted id (g' := g) (fun {_ _} look => by simp at look)⟩

def ErasingExpansion : Prop :=
  ∀ {v m n d g t}, ErasingStep v m n → ClosedFirst v →
    F1.HasType d g n t → SubjectPreservation.WellFormed d g →
      F1.HasType d g m t

private theorem erase_beta_root {b v d g t : _}
    (unused : occurrences 0 b = 0)
    (closedFirst : ClosedFirst v)
    (h : F1.HasType d g (Subject.inst b v) t) :
    F1.HasType d g (.app (.lam b) v) t := by
  obtain ⟨p, hv⟩ := closed_typing_in_context closedFirst d g
  have hsub : F1.HasType d g
      (Subject.subst (LinearExpansion.eraseSub 0 v) b) t := by
    simpa [Subject.inst, LinearExpansion.eraseSub_zero] using h
  have body : F1.HasType d (LinearExpansion.insertAt 0 p g) b t :=
    PolymorphicExpansion.unused hsub unused p
  have body' : F1.HasType d (p :: g) b t := by
    simpa [LinearExpansion.insertAt] using body
  exact .app (.lam (F1.Boundary.typing_is_proper hv) body') hv

private theorem erase_restores_step (closedFirst : ClosedFirst v) (e : ErasingStep v m n) :
    PolymorphicExpansion.Restores m n := by
  induction e with
  | beta b unused _ => exact fun _ h => erase_beta_root unused closedFirst h
  | lam _ ih => exact ih.lam
  | left _ ih => exact ih.left
  | right _ ih => exact ih.right

/-- Closed erasing beta steps also reverse at every impredicative F₁ type.
The operand is typed independently in the empty context, then weakened to
the exact ambient context; the result type and all declarations are kept. -/
theorem erasing_expansion : ErasingExpansion := by
  intro v m n d g t e closedFirst h wf
  exact erase_restores_step closedFirst e wf h

private theorem first_descendant (path : Descendant u m) : F1.Typable m → F1.Typable u := by
  induction path with
  | here => exact id
  | lam _ ih => exact fun h => ih (FixedResultReduction.body_typable h)
  | left _ ih => exact fun h => ih (FixedResultReduction.function_typable h)
  | right _ ih => exact fun h => ih (FixedResultReduction.argument_typable h)

/-- A closed erasure splits F₁ typability into two strictly smaller questions.
The two typings on the right can have different contexts and results. -/
theorem erasing_iff (step : ErasingStep v m n) :
    F1.Typable m ↔ F1.Typable n ∧ F1.Typable v := by
  constructor
  · intro h
    have operand := first_descendant (erasing_operand_descendant step) h
    obtain ⟨d,g,t,ctx,wf,typed⟩ := h
    exact ⟨⟨d,g,t,ctx,wf,SubjectPreservation.typing_step typed wf (subject_step_of_erasing step)⟩,operand⟩
  · rintro ⟨⟨d,g,t,ctx,wf,typed⟩,hv⟩
    have operand := FixedOperator.closed_first hv (erasing_operand_closed step)
    exact ⟨d,g,t,ctx,wf,erasing_expansion step operand typed wf⟩

theorem minimal_bad_avoids_closed_erasure {m : Term} (minimal : MinimalBad m) :
    ∀ {v n}, ¬ ErasingStep v m n := by
  intro v n step
  have smaller (u : Term) (lt : constructors u < constructors m) (src : Omega.Typable u) :
      F1.Typable u := by
    apply Classical.byContradiction
    intro no
    exact (Nat.not_le_of_gt lt) (minimal.2 u ⟨src,no⟩)
  obtain ⟨d,g,t,wf,source⟩ := minimal.1.1
  have hn : Omega.Typable n := ⟨d,g,t,wf,omega_step source wf (subject_step_of_erasing step)⟩
  have hv := omega_child_typable minimal.1.1 (erasing_operand_descendant step)
  exact minimal.1.2 ((erasing_iff step).mpr
    ⟨smaller n (erasing_step_size step) hn, smaller v (erasing_operand_size step) hv⟩)

/-! The promised global form for a least counterexample. -/
theorem minimal_bad_avoids_both {m : Term} (minimal : MinimalBad m) :
    (∀ n, ¬ LinearExpansion.LinearStep m n) ∧
      (∀ v n, ¬ ErasingStep v m n) := by
  constructor
  · intro n
    exact minimal_bad_avoids_once minimal
  · intro v n
    exact minimal_bad_avoids_closed_erasure minimal

theorem exists_minimal_bad_avoiding_both
    (h : ¬ (∀ m, Omega.Typable m → F1.Typable m)) :
    ∃ m, MinimalBad m ∧
      (∀ n, ¬ LinearExpansion.LinearStep m n) ∧
      (∀ v n, ¬ ErasingStep v m n) := by
  obtain ⟨m, minimal⟩ := exists_minimal_bad_of_not_collapse h
  exact ⟨m, minimal, (minimal_bad_avoids_both minimal).1,
    (minimal_bad_avoids_both minimal).2⟩

/-- It suffices to lower source-typable terms containing neither forbidden step. -/
theorem collapse_iff_residual :
    (∀ m, Omega.Typable m → F1.Typable m) ↔
    ∀ m, (∀ n, ¬ LinearExpansion.LinearStep m n) → (∀ v n, ¬ ErasingStep v m n) →
      Omega.Typable m → F1.Typable m := by
  constructor
  · exact fun all m _ _ => all m
  · intro residual
    apply Classical.byContradiction
    intro no
    obtain ⟨m,minimal,once,erase⟩ := exists_minimal_bad_avoiding_both no
    exact minimal.1.2 (residual m once erase minimal.1.1)

/-! ## Inhabited controls and the nonclosed boundary -/

theorem identity_first : F1.Typable Term.identity := by
  exact ⟨[], [], _, trivial, by simp, F1.polymorphicIdentity⟩

theorem identity_closed_first : ClosedFirst Term.identity :=
  ⟨_, F1.polymorphicIdentity⟩

private abbrev identityTy : Ty :=
  .all .star (.arr (.var 0) (.var 0))

theorem once_control :
    LinearExpansion.LinearStep
      (.app (.lam (.var 0)) Term.identity)
      (Subject.inst (.var 0) Term.identity) :=
  .beta _ _ rfl

theorem once_control_size :
    constructors (Subject.inst (.var 0) Term.identity) + 2 =
      constructors (.app (.lam (.var 0)) Term.identity) :=
  SingleUseReduction.size_step once_control

theorem closed_erasure_control :
    ErasingStep Term.identity
      (.app (.lam (.var 1)) Term.identity)
      (Subject.inst (.var 1) Term.identity) :=
  .beta _ rfl rfl

theorem closed_erasure_typing_control :
    F1.HasType [] [identityTy]
      (.app (.lam (.var 1)) Term.identity) identityTy := by
  have ik : F1.HasKind [] identityTy .star :=
    F1.Boundary.typing_is_proper F1.polymorphicIdentity
  have reduct : F1.HasType [] [identityTy] (.var 0) identityTy :=
    .var rfl ik
  have wf : SubjectPreservation.WellFormed [] [identityTy] := by
    intro t ht
    have eq : t = identityTy := List.mem_singleton.mp ht
    exact eq ▸ ik
  simpa [Subject.inst, Subject.subst, Subject.one] using
    (erasing_expansion closed_erasure_control identity_closed_first reduct wf)

theorem open_operand_not_closed : freeWidth (.var 0) = 1 := rfl

/-! The discarded operand in this raw redex depends on the ambient variable;
it is consequently outside `ErasingStep`, even though the body erases its
bound parameter. -/
theorem open_operand_control :
    ¬ ∃ n, ErasingStep (.var 0)
      (.app (.lam (.var 1)) (.var 0)) n := by
  rintro ⟨n, step⟩
  cases step with
  | beta b unused closed =>
    simp [freeWidth] at closed
  | left inner =>
    cases inner with
    | lam inner =>
      cases inner
  | right inner =>
    cases inner

end FrontierResearch.Lowering.SmallestWitness
