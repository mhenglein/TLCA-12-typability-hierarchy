import FrontierResearch.Lowering.LeadingBinders
import FrontierResearch.Lowering.ApplicationResultRead
import FrontierResearch.Lowering.IdentityLookup
import FrontierResearch.Lowering.SpliceOmega
import FrontierResearch.Lowering.SmallestWitness

/-! For the same opening operation on raw terms, unrestricted Fω supplies
a typing of the smaller call. Together with F₁ rebinding this gives a
strict reduction on potential counterexamples. -/
namespace FrontierResearch.Lowering.OpenHeadSource

open Problem5 Problem5.Omega
open LeadingBinders
open Subject
open LocalKinding LocalSubstitution
open CriticalDemands
open LinearNormal

private abbrev WellFormed (d : List Kind) (g : List Ty) : Prop :=
  ∀ t ∈ g, HasKind d t .star

private theorem weak_head (h : HasType d g m t) (q : Ty) :
    HasType d (q :: g) (Subject.rename Nat.succ m) t := by
  apply SpliceOmega.typing_rename h Nat.succ
  intro i a look
  simpa using look

/- Specialize type generalizations at a well-kinded constructor to expose
   the body under one term parameter. -/
private theorem one_lambda
    (h : HasType d g m t) (eq : m = .lam body) :
    ∃ a b, HasKind d a .star ∧ HasType d (a :: g) body b := by
  induction h generalizing body with
  | var look hk => cases eq
  | lam ka hb =>
    cases eq
    exact ⟨_, _, ka, hb⟩
  | app hf hu => cases eq
  | @gen q d g m b _ ih =>
    obtain ⟨a, c, ka, bodyTyping⟩ := ih eq
    let fill : Ty := SpliceOmega.filler q
    have fillKind : HasKind d fill q := SpliceOmega.filler_kind d q
    have env : LocalSubstitution.Valid (q :: d) d
        (FiniteClients.oneSub fill) := LocalSubstitution.single_valid fillKind
    have specialized := PointwiseSource.substitute_types bodyTyping env
    have specializedKind := LocalKinding.kind_subst ka env
    rw [List.map_cons, SpliceOmega.reopen] at specialized
    exact ⟨a.subst (FiniteClients.oneSub fill),
      c.subst (FiniteClients.oneSub fill), specializedKind, specialized⟩
  | inst hb hk ih => exact ih eq
  | conv hb cv hk ih => exact ih eq

/- Iterate `one_lambda`.  `pre` is ordered from nearest to farthest binder,
  exactly as required by `LeadingBinders.front` and `liftOperand`. -/
private theorem leading_body (k : Nat) (h : HasType d g (bind k body) t) :
    ∃ pre, pre.length = k ∧ WellFormed d pre ∧
      ∃ s, HasType d (pre ++ g) body s := by
  induction k generalizing g t with
  | zero => exact ⟨[], rfl, (by intro q hq; cases hq), t, h⟩
  | succ k ih =>
    have hshape : bind (k + 1) body = .lam (bind k body) := rfl
    obtain ⟨a, s, ka, inner⟩ := one_lambda h hshape
    obtain ⟨pre, plen, preWf, result, bodyTyping⟩ :=
      ih (g := a :: g) (t := s) inner
    refine ⟨pre ++ [a], ?_, ?_, result, ?_⟩
    · simp [plen]
    · intro q hq
      rcases List.mem_append.mp hq with left | right
      · exact preWf q left
      · rcases List.mem_singleton.mp right with rfl
        exact ka
    · simpa [List.append_assoc] using bodyTyping

private theorem shift_operand (pre : List Ty) (h : HasType d g u p) :
    HasType d (pre ++ g) (liftOperand pre.length u) p := by
  induction pre with
  | nil => simpa [liftOperand] using h
  | cons a pre ih =>
    have shifted := weak_head ih a
    simpa [liftOperand, List.cons_append, Nat.succ_eq_add_one] using shifted

private theorem target_wf (pre : List Ty) (wfPre : WellFormed d pre)
    (wf : WellFormed d g) : WellFormed d (pre ++ g) := by
  intro q hq
  rcases List.mem_append.mp hq with left | right
  · exact wfPre q left
  · exact wf q right

/-- Opening a returned lambda prefix preserves existence of an unrestricted
Fω typing, with a possibly different context and result. -/
theorem open_head_source (k : Nat) (b u : Term)
    (h : Omega.Typable (.app (.lam (bind k b)) u)) :
    Omega.Typable (opened k b u) := by
  obtain ⟨d, g, t, wf, typed⟩ := h
  obtain ⟨p, r, op, arg⟩ := ApplicationResultRead.operands typed
  have appKind : HasKind d (.arr p r) .star := LocalKinding.proper op
  have pKind : HasKind d p .star := LocalTrace.left appKind
  have rKind : HasKind d r .star := LocalTrace.right appKind
  have body := IdentityLookup.body_at_arrow op wf pKind rKind
  obtain ⟨pre, plen, preWf, result, bodyTyping⟩ :=
    leading_body k body
  have exposedTyping : HasType d (p :: (pre ++ g)) (exposed pre.length b) result :=
    SpliceOmega.typing_rename bodyTyping (front pre.length)
      (g' := p :: (pre ++ g)) (front_lookup pre)
  have shifted : HasType d (pre ++ g) (liftOperand pre.length u) p :=
    shift_operand pre arg
  have function : HasType d (pre ++ g) (.lam (exposed pre.length b))
      (.arr p result) := .lam pKind exposedTyping
  have application : HasType d (pre ++ g) (opened k b u) result := by
    simpa [opened, plen] using HasType.app function shifted
  refine ⟨d, pre ++ g, result, target_wf pre preWf wf, application⟩

private theorem constructors_bind (k : Nat) (b : Term) :
    constructors (LeadingBinders.bind k b) = constructors b + k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [LeadingBinders.bind, constructors, ih]
    omega

private theorem constructors_liftOperand (k : Nat) (u : Term) :
    constructors (liftOperand k u) = constructors u := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [liftOperand, constructors_rename, ih]

theorem opened_size (k : Nat) (b u : Term) :
    constructors (opened k b u) + k =
      constructors (.app (.lam (LeadingBinders.bind k b)) u) := by
  simp only [opened, exposed, constructors, constructors_rename,
    constructors_bind, constructors_liftOperand]
  omega

theorem opened_strict (k : Nat) (b u : Term) (hk : 0 < k) :
    constructors (opened k b u) <
      constructors (.app (.lam (LeadingBinders.bind k b)) u) := by
  have eq := opened_size k b u
  omega

/-- Opening preserves both parts of a hypothetical counterexample. -/
theorem bad_opened (bad : SmallestWitness.Bad (.app (.lam (bind k b)) u)) :
    SmallestWitness.Bad (opened k b u) :=
  ⟨open_head_source k b u bad.1, fun h => bad.2 (rebind h)⟩

/-- A counterexample of least constructor size cannot return an unapplied
leading lambda inside its head redex. -/
theorem no_minimal (k : Nat) (b u : Term) (hk : 0 < k)
    (minimal : SmallestWitness.MinimalBad (.app (.lam (bind k b)) u)) : False :=
  (Nat.not_le_of_gt (opened_strict k b u hk)) (minimal.2 _ (bad_opened minimal.1))

end FrontierResearch.Lowering.OpenHeadSource
