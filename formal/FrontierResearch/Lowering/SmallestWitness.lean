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

The operand is carried by the relation.  Thus `ErasingStep v m n` says that
the same closed operand `v` is discarded by one beta redex somewhere in `m`.
The `ErasingExpansion` premise is the exact ambient-context statement still
needed for the open-term case: from an F₁ typing of the reduct and an
independent F₁ typing of closed `v`, reinsert the erased redex without
changing the enclosing `(d,g,t)` judgment or its well-formedness witness.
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

private theorem subject_step_of_erasing {v m n : Term} :
    ErasingStep v m n → Subject.Step m n
  | .beta b _ _ => .beta b v
  | .lam h => .lam (subject_step_of_erasing h)
  | .left h => .left (subject_step_of_erasing h)
  | .right h => .right (subject_step_of_erasing h)

private theorem erasing_step_size {v m n : Term} (e : ErasingStep v m n) :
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

private theorem erasing_operand_size {v m n : Term} (e : ErasingStep v m n) :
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

private theorem erasing_operand_closed {v m n : Term}
    (e : ErasingStep v m n) : freeWidth v = 0 := by
  induction e with
  | beta b unused closed => exact closed
  | lam inner ih => exact ih
  | left inner ih => exact ih
  | right inner ih => exact ih

def ClosedFirst (v : Term) : Prop := ∃ a, F1.HasType [] [] v a

private theorem rename_bounded (m : Term) (depth : Nat)
    (scope : freeWidth m ≤ depth) (r : Nat → Nat)
    (fixed : ∀ i, i < depth → r i = i) :
    Subject.rename r m = m := by
  induction m generalizing depth r with
  | var i =>
    have hi : i < depth := by
      change i + 1 ≤ depth at scope
      omega
    simp [Subject.rename, fixed i hi]
  | app f u ihf ihu =>
    have parts := Nat.max_le.mp scope
    simp [Subject.rename, ihf depth parts.1 r fixed, ihu depth parts.2 r fixed]
  | lam b ih =>
    apply congrArg Term.lam
    apply ih (depth := depth + 1) (r := upRen r)
    · simp only [freeWidth] at scope
      omega
    · intro i hi
      cases i with
      | zero => rfl
      | succ i =>
        simp only [upRen]
        simpa using congrArg Nat.succ (fixed i (by omega))

private theorem rename_closed (m : Term) (scope : freeWidth m = 0) :
    Subject.rename Nat.succ m = m := by
  apply rename_bounded m 0 (by simpa using scope) Nat.succ
  intro i hi
  omega

private theorem weaken_closed_context {d : List Kind} {v : Term} {a : Ty}
    (h : F1.HasType d [] v a) (closed : freeWidth v = 0) :
    ∀ g, F1.HasType d g v a := by
  intro g
  induction g with
  | nil => exact h
  | cons q g ih =>
    have weakened := SubjectPreservation.typing_weaken_head ih q
    simpa [rename_closed v closed] using weakened

private theorem closed_typing_in_context {v : Term}
    (closedFirst : ClosedFirst v) (closed : freeWidth v = 0)
    (d : List Kind) (g : List Ty) : ∃ a, F1.HasType d g v a := by
  obtain ⟨a, h⟩ := closedFirst
  have lifted : F1.HasType d [] v (a.subst (fun _ => .var 0)) :=
    F1Abstraction.type_subst h (e := d) (s := fun _ => .var 0)
      (by intro i k look; cases look)
  exact ⟨_, weaken_closed_context lifted closed g⟩

def ErasingExpansion : Prop :=
  ∀ {v m n d g t}, ErasingStep v m n → ClosedFirst v →
    F1.HasType d g n t → SubjectPreservation.WellFormed d g →
      F1.HasType d g m t

private theorem erase_beta_root {b v d g t : _}
    (unused : occurrences 0 b = 0) (closed : freeWidth v = 0)
    (closedFirst : ClosedFirst v)
    (h : F1.HasType d g (Subject.inst b v) t)
    (_wf : SubjectPreservation.WellFormed d g) :
    F1.HasType d g (.app (.lam b) v) t := by
  obtain ⟨p, hv⟩ := closed_typing_in_context closedFirst closed d g
  have hsub : F1.HasType d g
      (Subject.subst (LinearExpansion.eraseSub 0 v) b) t := by
    simpa [Subject.inst, LinearExpansion.eraseSub_zero] using h
  have body : F1.HasType d (LinearExpansion.insertAt 0 p g) b t :=
    PolymorphicExpansion.unused hsub unused p
  have body' : F1.HasType d (p :: g) b t := by
    simpa [LinearExpansion.insertAt] using body
  exact .app (.lam (F1.Boundary.typing_is_proper hv) body') hv

private theorem erase_well_cons (hk : F1.HasKind d t .star)
    (wf : SubjectPreservation.WellFormed d g) :
    SubjectPreservation.WellFormed d (t :: g) := by
  intro u hu
  rcases List.mem_cons.mp hu with rfl | hu
  · exact hk
  · exact wf _ hu

private theorem erase_well_shift (wf : SubjectPreservation.WellFormed d g)
    (q : Kind) : SubjectPreservation.WellFormed (q :: d)
      (g.map (Ty.rename Nat.succ)) := by
  intro u hu
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hu
  exact F1.Boundary.kind_rename (wf _ ha)
    (fun {_ _} look => by simpa using look)

private def EraseRestores (original reduct : Term) : Prop :=
  ∀ {d g t}, SubjectPreservation.WellFormed d g →
    F1.HasType d g reduct t → F1.HasType d g original t

private def EraseSameChildren : Term → Term → Prop
  | .var i, .var j => i = j
  | .lam a, .lam b => EraseRestores a b
  | .app f u, .app g v => EraseRestores f g ∧ EraseRestores u v
  | _, _ => False

private theorem erase_rebuild (h : F1.HasType d g n t) :
    ∀ m, EraseSameChildren m n → SubjectPreservation.WellFormed d g →
      F1.HasType d g m t := by
  induction h with
  | var look hk =>
    intro m rel wf
    cases m with
    | var i => cases rel; exact .var look hk
    | lam | app => exact False.elim rel
  | lam hk body _ =>
    intro m rel wf
    cases m with
    | lam b => exact .lam hk (rel (erase_well_cons hk wf) body)
    | var | app => exact False.elim rel
  | app hf hu _ _ =>
    intro m rel wf
    cases m with
    | app f u => exact .app (rel.1 wf hf) (rel.2 wf hu)
    | var | lam => exact False.elim rel
  | gen h ih => exact fun m rel wf => .gen (ih m rel (erase_well_shift wf _))
  | inst h hk ih => exact fun m rel wf => .inst (ih m rel wf) hk
  | conv h cv hk ih => exact fun m rel wf => .conv (ih m rel wf) cv hk

private theorem erase_restores_step {v m n : Term}
    (closedFirst : ClosedFirst v) (e : ErasingStep v m n) :
    EraseRestores m n := by
  induction e with
  | beta b unused closed =>
    exact fun wf h => erase_beta_root unused closed closedFirst h wf
  | lam inner ih => exact fun wf h => erase_rebuild h _ ih wf
  | left inner ih =>
    exact fun wf h => erase_rebuild h _ ⟨ih, fun _ h => h⟩ wf
  | right inner ih =>
    exact fun wf h => erase_rebuild h _ ⟨fun _ h => h, ih⟩ wf

/-- Closed erasing beta steps also reverse at every impredicative F₁ type.
The operand is typed independently in the empty context, then weakened to
the exact ambient context; the result type and all declarations are kept. -/
theorem erasing_expansion : ErasingExpansion := by
  intro v m n d g t e closedFirst h wf
  exact erase_restores_step closedFirst e wf h

theorem minimal_bad_avoids_closed_erasure
    {m : Term} (minimal : MinimalBad m) :
    ∀ {v n}, ¬ ErasingStep v m n := by
  intro v n step
  rcases minimal.1.1 with ⟨d, g, a, source_wf, source⟩
  have reduced_source : Omega.HasType d g n a :=
    omega_step source source_wf (subject_step_of_erasing step)
  have operand_typable : F1.Typable v := by
    by_cases first : F1.Typable v
    · exact first
    · have operand_bad : Bad v :=
        ⟨omega_child_typable minimal.1.1 (erasing_operand_descendant step), first⟩
      have le := minimal.2 v operand_bad
      have strict := erasing_operand_size step
      omega
  have operand_closed_first : ClosedFirst v :=
    FixedOperator.closed_first operand_typable (erasing_operand_closed step)
  have reduced_bad : Bad n := by
    refine ⟨⟨d, g, a, source_wf, reduced_source⟩, ?_⟩
    intro reduced_first
    rcases reduced_first with ⟨d', g', t, first_ctx, wf, typed⟩
    have restored := erasing_expansion step operand_closed_first typed wf
    exact minimal.1.2 ⟨d', g', t, first_ctx, wf, restored⟩
  have le := minimal.2 n reduced_bad
  have strict := erasing_step_size step
  omega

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
