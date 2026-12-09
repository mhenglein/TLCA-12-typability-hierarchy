import FrontierResearch.Lowering.LinearNormal
import FrontierResearch.Lowering.SingleRedex
import FrontierResearch.Lowering.SpliceOmega

/-! #70: a minimal-counterexample reduction principle.

The raw term is allowed to be open.  The size used here is the number of
lambda and application constructors, so variable indices do not affect the
minimality argument.  The two exclusion theorems deliberately expose their
local expansion hypotheses.  This keeps the exact remaining mathematical
gap visible: #68 supplies the first hypothesis, while closed erasing
redexes still need a general ambient-context expansion theorem.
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

/-! ## Constructor accounting for contextual beta steps -/

private theorem constructors_rename (m : Term) (r : Nat → Nat) :
    constructors (Subject.rename r m) = constructors m := by
  induction m generalizing r with
  | var => rfl
  | lam b ih => simp [Subject.rename, constructors, ih]
  | app f u hf hu => simp [Subject.rename, constructors, hf, hu]

private theorem constructors_subst (m : Term) (s : Nat → Term) :
    constructors (Subject.subst s m) =
      constructors m + RelevantSupport.weight (fun i => constructors (s i)) m := by
  induction m generalizing s with
  | var i => simp [Subject.subst, constructors, RelevantSupport.weight]
  | app f u hf hu =>
    simp only [Subject.subst, constructors, hf, hu, RelevantSupport.weight]
    omega
  | lam b ih =>
    change constructors (Subject.subst (Subject.lift s) b) + 1 =
      constructors b + 1 + RelevantSupport.weight _ b
    rw [ih]
    have env : (fun i => constructors (Subject.lift s i)) =
        (fun i => match i with | 0 => 0 | j+1 => constructors (s j)) := by
      funext i
      cases i with
      | zero => rfl
      | succ i => exact constructors_rename _ _
    rw [env]
    exact Nat.add_right_comm _ _ _

private theorem constructors_inst (b u : Term) :
    constructors (Subject.inst b u) =
      constructors b + constructors u * occurrences 0 b := by
  rw [Subject.inst, constructors_subst]
  have env : (fun i => constructors (Subject.one u i)) =
      fun j => if 0 = j then constructors u else 0 := by
    funext i
    cases i <;> rfl
  rw [env, RelevantSupport.weight_at]

private theorem linear_step_size
    (e : LinearExpansion.LinearStep m n) :
    constructors n + 2 = constructors m := by
  induction e with
  | beta b v once =>
    simp only [constructors_inst, once, Nat.mul_one, constructors]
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

private theorem subject_step_of_linear {m n : Term} :
    LinearExpansion.LinearStep m n → Subject.Step m n
  | .beta b v _ => .beta b v
  | .lam h => .lam (subject_step_of_linear h)
  | .left h => .left (subject_step_of_linear h)
  | .right h => .right (subject_step_of_linear h)

private theorem omega_step (h : Omega.HasType d g m a)
    (wf : ∀ t ∈ g, Omega.HasKind d t .star)
    (step : Subject.Step m n) : Omega.HasType d g n a :=
  SpliceOmega.typing_steps h wf (.cons step (.refl _))

/-! ## Once-used exclusion

`reverse` is intentionally an argument.  The theorem is therefore usable on
the base checkout and can be instantiated directly with
`PolymorphicExpansion.reverse_step` after #68 is merged.  Notice that the
source kind and term contexts are not changed: the only weakening obligation
is the well-formed-context premise needed by the reverse derivation.
-/

def ReverseLinear : Prop :=
  ∀ {m n d g t}, LinearExpansion.LinearStep m n →
    F1.HasType d g n t → SubjectPreservation.WellFormed d g →
      F1.HasType d g m t

theorem minimal_bad_avoids_once
    (reverse : ReverseLinear) {m : Term} (minimal : MinimalBad m) :
    ∀ {n}, ¬ LinearExpansion.LinearStep m n := by
  intro n step
  rcases minimal.1.1 with ⟨d, g, a, source_wf, source⟩
  have reduced_source : Omega.HasType d g n a :=
    omega_step source source_wf (subject_step_of_linear step)
  have reduced_bad : Bad n := by
    refine ⟨⟨d, g, a, source_wf, reduced_source⟩, ?_⟩
    intro reduced_first
    rcases reduced_first with ⟨d', g', t, first_ctx, wf, typed⟩
    have restored := reverse step typed wf
    exact minimal.1.2 ⟨d', g', t, first_ctx, wf, restored⟩
  have le := minimal.2 n reduced_bad
  have decrease : constructors n < constructors m := by
    have exact_size := linear_step_size step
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

def ErasingExpansion : Prop :=
  ∀ {v m n d g t}, ErasingStep v m n → ClosedFirst v →
    F1.HasType d g n t → SubjectPreservation.WellFormed d g →
      F1.HasType d g m t

theorem minimal_bad_avoids_closed_erasure
    {m : Term} (expand : ErasingExpansion)
    (minimal : MinimalBad m) :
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
    have restored := expand step operand_closed_first typed wf
    exact minimal.1.2 ⟨d', g', t, first_ctx, wf, restored⟩
  have le := minimal.2 n reduced_bad
  have strict := erasing_step_size step
  omega

/-! ## Inhabited controls and the nonclosed boundary -/

theorem identity_first : F1.Typable Term.identity := by
  exact ⟨[], [], _, trivial, by simp, F1.polymorphicIdentity⟩

theorem identity_closed_first : ClosedFirst Term.identity :=
  ⟨_, F1.polymorphicIdentity⟩

theorem once_control :
    LinearExpansion.LinearStep
      (.app (.lam (.var 0)) Term.identity)
      (Subject.inst (.var 0) Term.identity) :=
  .beta _ _ rfl

theorem once_control_size :
    constructors (Subject.inst (.var 0) Term.identity) + 2 =
      constructors (.app (.lam (.var 0)) Term.identity) :=
  linear_step_size once_control

theorem closed_erasure_control :
    ErasingStep Term.identity
      (.app (.lam (.var 1)) Term.identity)
      (Subject.inst (.var 1) Term.identity) :=
  .beta _ rfl rfl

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
