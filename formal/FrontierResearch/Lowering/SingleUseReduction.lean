import FrontierResearch.Lowering.PolymorphicExpansion

/-! A terminating reduction of the full open problem. The reducer contracts
only beta-redexes whose bound variable occurs once, in any subterm. Its output
can still have erasing or duplicating redexes. -/
namespace FrontierResearch.Lowering.SingleUseReduction

open Problem5 Problem5.Omega Subject FixedOperator SingleRedex
open LinearExpansion LinearNormal SubjectPreservation PolymorphicExpansion

private def root? : Term → Term → Option Term
  | .lam b, u => if occurrences 0 b = 1 then some (Subject.inst b u) else none
  | _, _ => none

private def first (x y : Option Term) : Option Term :=
  match x with
  | some u => some u
  | none => y

private theorem first_some {x y : Option Term} (h : first x y = some n) :
    x = some n ∨ y = some n := by
  cases x with
  | some u => exact Or.inl h
  | none => exact Or.inr h

private theorem first_none {x y : Option Term} : first x y = none ↔ x = none ∧ y = none := by
  cases x <;> simp [first]

/-- Choose a single-use redex, trying the root before the two children. -/
def next? : Term → Option Term
  | .var _ => none
  | .lam b => (next? b).map Term.lam
  | .app f u => first (root? f u)
      (first ((next? f).map (fun f' => .app f' u)) ((next? u).map (Term.app f)))

private theorem root_sound (h : root? f u = some n) : LinearStep (.app f u) n := by
  cases f with
  | var | app => cases h
  | lam b =>
    simp only [root?] at h
    split at h
    · cases h; exact .beta _ _ ‹_›
    · cases h

theorem next_sound (m : Term) {n : Term} (h : next? m = some n) : LinearStep m n := by
  induction m generalizing n with
  | var => cases h
  | lam b ih =>
    obtain ⟨v,hv,rfl⟩ := Option.map_eq_some_iff.mp h
    exact .lam (ih hv)
  | app f u ihf ihu =>
    rcases first_some h with root | kids
    · exact root_sound root
    · rcases first_some kids with left | right
      · obtain ⟨v,hv,rfl⟩ := Option.map_eq_some_iff.mp left
        exact .left (ihf hv)
      · obtain ⟨v,hv,rfl⟩ := Option.map_eq_some_iff.mp right
        exact .right (ihu hv)

private theorem step_has_next (e : LinearStep m n) : next? m ≠ none := by
  induction e with
  | beta b u once => simp [next?, first, root?, once]
  | lam inner ih => simpa [next?] using ih
  | left inner ih =>
    intro h
    have left := (first_none.mp (first_none.mp h).2).1
    exact ih (by simpa using left)
  | right inner ih =>
    intro h
    have right := (first_none.mp (first_none.mp h).2).2
    exact ih (by simpa using right)

/-- Stopping means there is no once-used redex at any position. -/
theorem next_none_iff (m : Term) : next? m = none ↔ ∀ n, ¬ LinearStep m n := by
  constructor
  · exact fun h _ e => step_has_next e h
  · intro no
    cases h : next? m with
    | none => rfl
    | some n => exact (no _ (next_sound m h)).elim

theorem size_step (e : LinearStep m n) : constructors n + 2 = constructors m := by
  induction e with
  | beta b u once => simp only [constructors, constructors_inst, once, Nat.mul_one]; omega
  | lam inner ih | left inner ih | right inner ih => simp only [constructors]; omega

private def reduce (m : Term) : {n : Term // LinearSteps m n ∧ next? n = none} :=
  match h : next? m with
  | none => ⟨m, .refl m, h⟩
  | some n =>
    let result := reduce n
    ⟨result.val, .cons (next_sound m h) result.property.1, result.property.2⟩
termination_by constructors m
decreasing_by have smaller := size_step (next_sound m h); omega

/-- A computable representative obtained by exhausting once-used contractions. -/
def normalForm (m : Term) : Term := (reduce m).val

/-- One equation lets a proof check an explicit run of the normalizer. -/
theorem normalForm_step (m : Term) :
    normalForm m = match next? m with
      | none => m
      | some n => normalForm n := by
  unfold normalForm
  rw [reduce]
  split <;> rename_i h <;> simp only [h]

theorem path (m : Term) : LinearSteps m (normalForm m) := (reduce m).property.1

theorem stopped (m : Term) : next? (normalForm m) = none := (reduce m).property.2

theorem exact_iff (wf : WellFormed d g) :
    F1.HasType d g m t ↔ F1.HasType d g (normalForm m) t :=
  ⟨fun h => SubjectPreservation.typing_steps h wf (subject_steps_of_linear (path m)),
    fun h => reverse_steps (path m) h wf⟩

theorem typable_iff (m : Term) : F1.Typable m ↔ F1.Typable (normalForm m) := by
  constructor <;> rintro ⟨d,g,t,ctx,wf,h⟩
  · exact ⟨d,g,t,ctx,wf,(exact_iff wf).mp h⟩
  · exact ⟨d,g,t,ctx,wf,(exact_iff wf).mpr h⟩

theorem source (h : Omega.Typable m) : Omega.Typable (normalForm m) := by
  obtain ⟨d,g,t,wf,ht⟩ := h
  exact ⟨d,g,t,wf,SpliceOmega.typing_steps ht wf (subject_steps_of_linear (path m))⟩

/-- Full open-term collapse is equivalent to its restriction to terms without
a once-used beta redex anywhere in their syntax. -/
theorem collapse_iff :
    (∀ m, Omega.Typable m → F1.Typable m) ↔
    (∀ m, next? m = none → Omega.Typable m → F1.Typable m) := by
  constructor
  · exact fun all m _ => all m
  · exact fun restricted m hm => (typable_iff m).mpr (restricted _ (stopped m) (source hm))

/-- Any term with a single-use path all the way to a beta-normal term has
an F₁ typing. The endpoint may require impredicative polymorphism. -/
theorem typable_of_normal_endpoint (p : LinearSteps m n) (normal : redexes n = 0) :
    F1.Typable m := by
  obtain ⟨d,g,t,ctx,wf,h⟩ := normal_typable normal
  exact ⟨d,g,t,ctx,wf,reverse_steps p h wf⟩

/-- The two local binders really occur inside F X. The outer binder ranges
over unary type constructors, and the term context contains an assumption. -/
def unaryScheme : Ty :=
  .all (.arr .star .star) (.all .star
    (.arr (.app (.var 1) (.var 0)) (.app (.var 1) (.var 0))))

private abbrev atom := Ty.var 0
private abbrev testCtx := [Ty.arr unaryScheme atom]
private abbrev callBody := Term.app (.var 1) (.var 0)

private theorem scheme_kind (d : List Kind) : F1.HasKind d unaryScheme .star := by
  let k : Kind := .arr .star .star
  have fx : F1.HasKind (.star :: k :: d) (.app (.var 1) (.var 0)) .star :=
    .app (.var rfl) (.var rfl)
  exact .all (.all (.arr fx fx))

private theorem idScheme (d : List Kind) (g : List Ty) :
    F1.HasType d g Term.identity unaryScheme := by
  let k : Kind := .arr .star .star
  have fx : F1.HasKind (.star :: k :: d) (.app (.var 1) (.var 0)) .star :=
    .app (.var rfl) (.var rfl)
  exact .gen (.gen (.lam fx (.var rfl fx)))

/-- In f I the operand is generalized at two kinds. Neither the reduct nor
the unchanged context admits the earlier three-rule simple proof here. -/
theorem constructor_binder_control :
    F1.HasType [.star] testCtx (.app (.lam callBody) Term.identity) atom ∧
    ¬ NormalProducer.Simple [.star] testCtx (.app (.var 0) Term.identity) atom := by
  have kf : F1.HasKind [.star] (.arr unaryScheme atom) .star :=
    .arr (scheme_kind _) (.var rfl)
  have h : F1.HasType [.star] testCtx (.app (.var 0) Term.identity) atom :=
    .app (.var rfl kf) (idScheme _ _)
  constructor
  · apply PolymorphicExpansion.linear_beta (b := callBody) (by decide) h
    intro t ht
    cases List.mem_singleton.mp ht
    exact kf
  · intro simple
    cases simple with
    | app fn _ =>
      cases fn with
      | var look ordinary _ =>
        cases look
        cases ordinary with
        | arr dom _ => cases dom

/-- A normal endpoint can duplicate a binder and still be the result of
single-use reduction. A duplicating redex can itself be a stopping point. -/
theorem stop_controls :
    normalForm (.app Term.identity (.lam (.app (.var 0) (.var 0)))) =
        .lam (.app (.var 0) (.var 0)) ∧
    next? (.app (.lam (.app (.var 0) (.var 0))) Term.identity) = none ∧
    redexes (.app (.lam (.app (.var 0) (.var 0))) Term.identity) = 1 := by
  refine ⟨?_,rfl,rfl⟩
  change (reduce _).val = _
  rw [reduce]
  change (reduce (.lam (.app (.var 0) (.var 0)))).val = _
  rw [reduce]
  rfl

end FrontierResearch.Lowering.SingleUseReduction
