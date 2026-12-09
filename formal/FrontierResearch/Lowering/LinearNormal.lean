import FrontierResearch.Lowering.RelevantSupport
import FrontierResearch.Lowering.NormalProducer

/-! Every lambda binding exactly one occurrence is a syntactic condition.
Its beta steps preserve the condition and strictly decrease the number of
applications and lambdas, including for open terms. -/
namespace FrontierResearch.Lowering.LinearNormal

open Problem5 Problem5.Omega Subject SingleRedex FixedOperator RelevantSupport

/-- Free variables may repeat. Each lambda must bind exactly one occurrence. -/
def Linear : Term → Prop
  | .var _ => True
  | .lam b => occurrences 0 b = 1 ∧ Linear b
  | .app f u => Linear f ∧ Linear u

/-- Count applications and lambdas. This size is independent of variable indices. -/
def constructors : Term → Nat
  | .var _ => 0
  | .lam b => constructors b + 1
  | .app f u => constructors f + constructors u + 1

private theorem linear_rename (m : Term) (h : Linear m) (r : Nat → Nat) :
    Linear (Subject.rename r m) := by
  induction m generalizing r with
  | var => trivial
  | app f u hf hu => exact ⟨hf h.1 _, hu h.2 _⟩
  | lam b ih => exact ⟨(occurrences_upRen b r).trans h.1, ih h.2 _⟩

private theorem linear_subst (m : Term) (h : Linear m) (s : Nat → Term)
    (hs : ∀ i, Linear (s i)) : Linear (Subject.subst s m) := by
  induction m generalizing s with
  | var i => exact hs i
  | app f u hf hu => exact ⟨hf h.1 s hs, hu h.2 s hs⟩
  | lam b ih =>
    refine ⟨(occurrences_lift b s).trans h.1, ih h.2 _ ?_⟩
    rintro (_ | i)
    · trivial
    · exact linear_rename _ (hs i) _

private theorem constructors_rename (m : Term) (r : Nat → Nat) :
    constructors (Subject.rename r m) = constructors m := by
  induction m generalizing r with
  | var => rfl
  | lam b ih => simp [Subject.rename, constructors, ih]
  | app f u hf hu => simp [Subject.rename, constructors, hf, hu]

private theorem constructors_subst (m : Term) (s : Nat → Term) :
    constructors (Subject.subst s m) =
      constructors m + weight (fun i => constructors (s i)) m := by
  induction m generalizing s with
  | var i => simp [Subject.subst, constructors, weight]
  | app f u hf hu =>
    simp only [Subject.subst, constructors, hf, hu, weight]
    omega
  | lam b ih =>
    change constructors (Subject.subst (Subject.lift s) b) + 1 =
      constructors b + 1 + weight _ b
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
    constructors (Subject.inst b u) = constructors b + constructors u * occurrences 0 b := by
  rw [Subject.inst, constructors_subst]
  have env : (fun i => constructors (Subject.one u i)) =
      fun j => if 0 = j then constructors u else 0 := by funext i; cases i <;> rfl
  rw [env, weight_at]

/-- Every single beta contraction of a linearly bound term preserves every
free-variable count and removes two constructors. -/
theorem step (e : Subject.Step m n) (h : Linear m) :
    Linear n ∧ (∀ i, occurrences i n = occurrences i m) ∧
      constructors n + 2 = constructors m := by
  induction e with
  | beta b u =>
    obtain ⟨⟨once, hb⟩, hu⟩ := h
    refine ⟨linear_subst b hb (one u) ?_, ?_, ?_⟩
    · rintro (_ | i)
      · exact hu
      · trivial
    · intro i
      simp only [occurrences_inst, once, Nat.mul_one, occurrences]
    · simp only [constructors_inst, once, Nat.mul_one, constructors]
      omega
  | lam e ih =>
    obtain ⟨hn, eq, size⟩ := ih h.2
    exact ⟨⟨(eq 0).trans h.1, hn⟩, fun i => eq (i+1), by simp only [constructors]; omega⟩
  | left e ih =>
    obtain ⟨hn, eq, size⟩ := ih h.1
    exact ⟨⟨hn, h.2⟩, fun i => by simp only [occurrences, eq], by simp only [constructors]; omega⟩
  | right e ih =>
    obtain ⟨hn, eq, size⟩ := ih h.2
    exact ⟨⟨h.1, hn⟩, fun i => by simp only [occurrences, eq], by simp only [constructors]; omega⟩

private theorem normal_or_step (m : Term) : redexes m = 0 ∨ ∃ n, Subject.Step m n := by
  induction m with
  | var => exact .inl rfl
  | lam b ih =>
    rcases ih with norm | ⟨n, h⟩
    · exact .inl norm
    · exact .inr ⟨_, .lam h⟩
  | app f u hf hu =>
    rcases hf with nf | ⟨n, h⟩
    · rcases hu with nu | ⟨n, h⟩
      · cases f with
        | lam b => exact .inr ⟨_, .beta b u⟩
        | var i => left; change 0 + 0 + redexes u = 0; omega
        | app f v => left; change 0 + redexes (.app f v) + redexes u = 0; omega
      · exact .inr ⟨_, .right h⟩
    · exact .inr ⟨_, .left h⟩

/-- A finite reduction to normal form exists by strict decrease of syntax size.
The proof does not require a typing or closedness assumption. -/
theorem normalize (m : Term) (h : Linear m) : ∃ n, Subject.Steps m n ∧ redexes n = 0 := by
  rcases normal_or_step m with norm | ⟨n, e⟩
  · exact ⟨m, .refl m, norm⟩
  · obtain ⟨hn, _, size⟩ := step e h
    obtain ⟨p, path, norm⟩ := normalize n hn
    exact ⟨p, .cons e path, norm⟩
termination_by constructors m
decreasing_by omega

/-- Under a lambda, substituting an open term preserves its free indices. -/
theorem capture_control :
    Linear (.app (.lam (.lam (.app (.var 1) (.var 0)))) (.var 0)) ∧
    Subject.Step (.app (.lam (.lam (.app (.var 1) (.var 0)))) (.var 0))
      (.lam (.app (.var 1) (.var 0))) := by
  exact ⟨by simp [Linear, occurrences], .beta _ _⟩

end FrontierResearch.Lowering.LinearNormal
