import FrontierResearch.Lowering.TraceCheck

/-! A finite proof tree need not admit a finite table shared by all binders
of one kind. The table condition would generate a strictly longer argument
at each step, although the actual tree instantiates the high binder once. -/
namespace FrontierResearch.Lowering.GrowingObservations

open Problem5 Problem5.Omega OmegaTrace ProducersSyntax SourceForms TraceLowering TraceCheck

/-- The body x → … → x with n arrows, under its one proper type binder. -/
def arrows : Nat → Ty
  | 0 => .var 0
  | n + 1 => .arr (.var 0) (arrows n)

def input (n : Nat) : Ty := .abs .star (arrows n)

private theorem arrows_kind (n : Nat) : F1.HasKind (.star :: d) (arrows n) .star := by
  induction n with
  | zero => exact .var rfl
  | succ _ ih => exact .arr (.var rfl) ih

theorem input_first_kind (n : Nat) : F1.HasKind d (input n) Rigid.unary := .abs (arrows_kind n)

theorem input_kind (n : Nat) : HasKind d (input n) Rigid.unary := F1.Embedding.hasKind_embed (input_first_kind n)

theorem input_normal (n : Nat) : ConversionNormal.BetaNormal (input n) := by
  apply ConversionNormal.BetaNormal.abs
  induction n with
  | zero => exact .var
  | succ _ ih => exact .arr .var ih

private theorem input_rename (n : Nat) (r : Nat → Nat) : (input n).rename r = input n := by
  rw [← ConversionNormal.substVarRename]
  exact Shared.closed_omega_sub (input_kind (d := []) n) _

private def use (g : Ty) : Ty := .arr (.app (.var 0) g) (.app (.var 0) g)
def scheme (g : Ty) : Ty := .all Rigid.high (use g)
private def grow (g : Ty) : Ty := .abs .star (.arr (.var 0) (.app g (.var 0)))

/-- F = λg.∀K.K (λx.x → g x) → K (λx.x → g x). Inside λx, g has index two. -/
def transform : Ty := .abs Rigid.unary (scheme (grow (.var 2)))

theorem transform_kind : HasKind [] transform Rigid.high := by
  have g : HasKind [Rigid.high,Rigid.unary] (grow (.var 2)) Rigid.unary :=
    .abs (.arr (.var rfl) (.app (.var rfl) (.var rfl)))
  exact .abs (.all (.arr (.app (.var rfl) g) (.app (.var rfl) g)))

private theorem beta_at_var (n : Nat) : instantiate (arrows n) (.var 0) = arrows n := by
  induction n with
  | zero => rfl
  | succ n ih => change Ty.arr (.var 0) (instantiate (arrows n) (.var 0)) = .arr _ _; rw [ih]

/-- Each observed output under F introduces K at the next unary input. -/
theorem next_output (n : Nat) : Conv (.app transform (input n)) (scheme (input (n+1))) := by
  refine Conv.beta.trans ?_
  have replace : instantiate (scheme (grow (.var 2))) (input n) = scheme (grow (input n)) := by
    simp [instantiate, scheme, use, grow, Ty.subst, liftSub, input_rename]
  rw [replace]
  have inside : Conv (.app (input n) (.var 0)) (arrows n) :=
    beta_at_var n ▸ (Conv.beta (k := .star))
  have g : Conv (grow (input n)) (input (n+1)) := .abs (.arr .refl inside)
  exact .all (.arr (.app .refl g) (.app .refl g))

private def leaf (n : Nat) := Ty.app (.var 0) (input n)

private theorem leaf_normal (n : Nat) : ConversionNormal.BetaNormal (leaf n) :=
  .app .var (input_normal n) (by intro k b h; cases h)

private theorem with_normal (h : Fits p d t) (hn : ConversionNormal.BetaNormal t) : Shape p d t := by
  obtain ⟨u, hu, eq⟩ := h
  obtain ⟨_, l, r⟩ := ConversionCore.convJoin eq
  have e := (ConversionNormal.normalStarEq hn l).symm.trans (ConversionNormal.normalStarEq (shape_normal hu) r)
  exact e ▸ hu

private def listed (p : Policy) (n : Nat) : Prop :=
  ∃ i, (p.obs Rigid.high i).apply (.var 0) = leaf n

private theorem leaf_listed (ok : isShape p [Rigid.high] (leaf n) = true) : listed p n := by
  change matchesHead p [Rigid.high] (leaf n) = true at ok
  unfold listed
  apply of_decide_eq_true
  exact ok

private theorem scheme_listed (h : Fits p [] (scheme (input n))) : listed p n := by
  have normal : ConversionNormal.BetaNormal (scheme (input n)) :=
    .all (.arr (leaf_normal n) (leaf_normal n))
  have ok := (matches_iff p [] _).mpr (with_normal h normal)
  change (isShape p [Rigid.high] (leaf n) && isShape p [Rigid.high] (leaf n)) = true at ok
  exact leaf_listed (Bool.and_eq_true_iff.mp ok).1

private theorem advances (seed : listed p n)
    (outputs : ∀ i, Fits p [] ((p.obs Rigid.high i).apply transform)) : listed p (n+1) := by
  obtain ⟨i, occurrence⟩ := seed
  have selected := congrArg (fun t : Ty => t.subst (fun _ => transform)) occurrence
  change ((p.obs Rigid.high i).apply (.var 0)).subst _ = (leaf n).subst _ at selected
  rw [Observation.apply_subst] at selected
  have output := outputs i
  have at_input : (p.obs Rigid.high i).apply transform = .app transform (input n) := by
    simpa only [leaf, Ty.subst, Shared.closed_omega_sub (input_kind (d := []) n)] using selected
  rw [at_input] at output
  obtain ⟨u, h, eq⟩ := output
  exact scheme_listed ⟨u, h, (next_output n).sym.trans eq⟩

/-- One introduction at I, and one instantiation at F, on the raw identity.
Every Gₙ later forced on the shared table is closed and monomorphic. -/
def trace : Trace [] [] Term.identity (instantiate (use (input 0)) transform) := by
  have h : HasKind [Rigid.high] (leaf 0) .star := .app (.var rfl) (input_kind 0)
  exact .inst (.gen (.lam h (.var rfl h))) transform_kind

private def countArrows : Ty → Nat
  | .abs _ a | .app _ a => countArrows a
  | .arr _ b => countArrows b + 1
  | _ => 0

private theorem count_leaf (n : Nat) : countArrows (leaf n) = n := by
  change countArrows (arrows n) = n
  induction n with
  | zero => rfl
  | succ n ih => change countArrows (arrows n) + 1 = n+1; rw [ih]

theorem input_injective (h : input n = input j) : n = j := by
  have e := congrArg (fun t => countArrows (.app (.var 0) t)) h
  exact (count_leaf n).symm.trans (e.trans (count_leaf j))

private theorem finite_bound {n : Nat} (f : Fin n → Nat) : ∃ b, ∀ i, f i ≤ b := by
  induction n with
  | zero => exact ⟨0, fun i => Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨b, tail⟩ := ih (fun i => f i.succ)
    exact ⟨max (f 0) b, Fin.cases (Nat.le_max_left ..) (fun j => Nat.le_trans (tail j) (Nat.le_max_right ..))⟩

theorem no_shared_table (p : Policy) : ¬ Admissible p trace := by
  intro h
  change (Fits p [Rigid.high] (leaf 0) ∧ True) ∧
    (∀ i, Fits p [] ((p.obs Rigid.high i).apply transform)) at h
  have seed := leaf_listed ((matches_iff p [Rigid.high] _).mpr (with_normal h.1.1 (leaf_normal 0)))
  have all (n : Nat) : listed p n := by
    induction n with
    | zero => exact seed
    | succ n ih => exact advances ih h.2
  obtain ⟨b, bound⟩ := finite_bound (fun i => countArrows ((p.obs Rigid.high i).apply (.var 0)))
  obtain ⟨j, hj⟩ := all (b+1)
  have upper := bound j
  simp only [hj, count_leaf] at upper
  omega

private abbrev binderAt (n : Nat) : Binder :=
  ⟨Rigid.high, 1, fun _ => .arg (input n) (input_kind n) .done⟩

private def localScheme (n : Nat) : Code w :=
  .all (binderAt n) (.arr (.var (.here 0)) (.var (.here 0)))

/-- Two independently chosen finite tables handle that same instantiation.
The source classifies the returned constructor with K at G₁, and the target
has U → U with U = ∀X.X → X. -/
theorem local_tables :
    HasType [] [] Term.identity (.arr (scheme (input 1)) (scheme (input 1))) ∧
    F1.HasType [] [] Term.identity (.arr Rigid.unitTy Rigid.unitTy) := by
  have intro : Producers.Deriv (w := []) [] Term.identity (localScheme 0) := .gen (.lam (.var rfl))
  let inst : Producers.Instance [] (binderAt 0) :=
    ⟨transform, transform_kind, fun _ => localScheme 1, fun _ => next_output 0⟩
  exact (intro.inst inst).both

end FrontierResearch.Lowering.GrowingObservations
