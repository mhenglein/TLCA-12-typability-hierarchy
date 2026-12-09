import FrontierResearch.Lowering.OneUnusedSplice
import FrontierResearch.Lowering.NormalProducer

/-! A sharp head-arity boundary at the polymorphic identity type.
One fixed family of normal operators with two arguments encodes the open
typability problem. A normal closed one-argument use always lowers. -/
namespace FrontierResearch.Lowering.IdentityOperator

open Problem5 Problem5.Omega FixedResultReduction FixedOperator SingleRedex
open ObserverVariable (K W)
open NonErasingControl (uses)
open ProjectionGuard (unusedBinders)

/-- The polymorphic identity type ∀T.T→T. -/
abbrev U := Rigid.unitTy

private theorem uk (d : List Kind) : F1.HasKind d U .star :=
  .all (.arr (.var rfl) (.var rfl))

private theorem wk (d : List Kind) : F1.HasKind d W .star :=
  .all (.all (.arr (.var rfl) (.arr (.var rfl) (.var rfl))))

private theorem id_first (d : List Kind) (g : List Ty) : F1.HasType d g Term.identity U :=
  .gen (.lam (.var rfl) (.var rfl (.var rfl)))

private theorem k_first (d : List Kind) (g : List Ty) : F1.HasType d g K W :=
  .gen (.gen (.lam (.var rfl) (.lam (.var rfl) (.var (i := 1) rfl (.var rfl)))))

private def payload (u : Term) : Term := .app (.lam Term.identity) u

/-- p is the projection-guarded version of (λz.I) u. -/
def inner (u : Term) : Term := ProjectionGuard.operator (payload u)

/-- λr.(r p) K, where the outer r can have the identity type U. -/
def test (u : Term) : Term := .lam (.app (.app (.var 0) (Subject.rename Nat.succ (inner u))) K)

private theorem source_payload (h : HasType [] [] u a) : HasType [] [] (payload u) U :=
  .app (.lam (LocalKinding.proper h) (F1.Embedding.hasType_embed (id_first _ _))) h

private theorem first_payload (h : F1.HasType [] [] u a) : F1.HasType [] [] (payload u) U :=
  .app (.lam (F1.Boundary.typing_is_proper h) (id_first _ _)) h

private theorem ren_same (m : Term) (r : Nat → Nat) (h : ∀ i, i < freeWidth m → r i = i) :
    Subject.rename r m = m := by
  induction m generalizing r with
  | var i => exact congrArg Term.var (h i (Nat.lt_succ_self i))
  | app f v hf hv =>
    simp only [Subject.rename]
    rw [hf r (fun i hi => h i (Nat.lt_of_lt_of_le hi (Nat.le_max_left _ _))),
      hv r (fun i hi => h i (Nat.lt_of_lt_of_le hi (Nat.le_max_right _ _)))]
  | lam b ih =>
    apply congrArg Term.lam
    apply ih (upRen r)
    rintro (_ | i) hi
    · rfl
    · have bound : i < freeWidth (.lam b) := by simp only [freeWidth]; omega
      simp [upRen, h i bound]

private theorem inner_closed (sc : freeWidth u = 0) : freeWidth (inner u) = 0 := by
  have raw : freeWidth (payload u) = 0 := by simp [payload, freeWidth, Term.identity, sc]
  have scope := OneUnusedSplice.guard_scope (payload u) 0 Nat.succ (n := 1) (by decide) (by
    intro i hi
    rw [raw] at hi
    omega)
  change freeWidth (ProjectionGuard.guard 0 Nat.succ (payload u)) - 1 = 0
  omega

/-- These counts concern the original raw syntax, for every closed payload. -/
theorem shape (sc : freeWidth u = 0) :
    freeWidth (test u) = 0 ∧ redexes (test u) = 0 ∧ unusedBinders (test u) = 1 ∧
    occurrences 0 (.app (.app (.var 0) (Subject.rename Nat.succ (inner u))) K) = 1 ∧
    OneUseSpine.headArity (.app (.app (.var 0) (Subject.rename Nat.succ (inner u))) K) = 2 := by
  have ic := inner_closed sc
  have shift : Subject.rename Nat.succ (inner u) = inner u :=
    ren_same _ _ (by intro i hi; omega)
  have norm : redexes (inner u) = 0 := ProjectionGuard.guard_normal _ _ _
  have count : unusedBinders (.app (inner u) K) = 1 := ProjectionGuard.exact_unused _ _
  have far := OneUnusedSplice.no_far_use (inner u) 0 (Nat.le_of_eq ic)
  unfold test
  rw [shift]
  refine ⟨?_, ?_, ?_, ?_, rfl⟩
  · simp [freeWidth, ic, Term.kestrel, ObserverVariable.K]
  · change 0 + (0 + 0 + redexes (inner u)) + 0 = 0
    omega
  · change (if true then 0 else 1) + (0 + unusedBinders (inner u) + unusedBinders K) = 1
    change unusedBinders (inner u) + unusedBinders K = 1 at count
    simpa only [ite_true, Nat.zero_add] using count
  · simp [occurrences, far, K, Term.kestrel]

/-- Every closed source typing of the payload supplies the same source type U→U. -/
theorem source (h : HasType [] [] u a) : HasType [] [] (test u) (.arr U U) := by
  have pp := ProjectionGuard.operator_source (source_payload h)
  have p : HasType [] [U] (Subject.rename Nat.succ (inner u)) (.arr W U) :=
    SpliceOmega.typing_rename pp Nat.succ (fun {_ _} look => by simp at look)
  have r : HasType [] [U] (.var 0) U := .var rfl (F1.Embedding.hasKind_embed (uk []))
  have kr : F1.HasKind [] (.arr W U) .star := .arr (wk _) (uk _)
  have atP : HasType [] [U] (.var 0) (.arr (.arr W U) (.arr W U)) :=
    .inst r (F1.Embedding.hasKind_embed kr)
  exact .lam (F1.Embedding.hasKind_embed (uk [])) (.app (.app atP p) (F1.Embedding.hasType_embed (k_first _ _)))

private theorem build_first (h : F1.HasType [] [] u a) : F1.HasType [] [] (test u) (.arr U U) := by
  have p := SubjectPreservation.typing_weaken_head (ProjectionGuard.operator_first (first_payload h)) U
  have r : F1.HasType [] [U] (.var 0) U := .var rfl (uk _)
  have kr : F1.HasKind [] (.arr W U) .star := .arr (wk _) (uk _)
  have atP : F1.HasType [] [U] (.var 0) (.arr (.arr W U) (.arr W U)) := .inst r kr
  exact .lam (uk []) (.app (.app atP p) (k_first _ _))

private theorem exposes (u : Term) : Subject.Steps (.app (test u) Term.identity) (payload u) := by
  apply Subject.Steps.cons (.beta _ _)
  change Subject.Steps (.app (.app Term.identity (Subject.inst (Subject.rename Nat.succ (inner u)) Term.identity)) K) _
  rw [SpliceOmega.inst_rename]
  exact .cons (.left (.beta _ _)) (ProjectionGuard.closedTest_reduces (payload u))

/-- Pointwise, the prescribed result for this test recovers some F₁ typing of u. -/
theorem first_iff (sc : freeWidth u = 0) : F1.HasType [] [] (test u) (.arr U U) ↔ F1.Typable u := by
  constructor
  · intro h
    have exposed := SubjectPreservation.typing_steps (.app h (id_first _ _)) (by simp [SubjectPreservation.WellFormed]) (exposes u)
    exact argument_typable ⟨[],[],U,trivial,by simp,exposed⟩
  · intro h
    obtain ⟨a, hu⟩ := closed_first h sc
    exact build_first hu

/-- This quantifies over the specific closed tests generated from a source payload.
The left side includes every open raw term. -/
theorem collapse_iff : (∀ m, Omega.Typable m → F1.Typable m) ↔
    ∀ {u a}, HasType [] [] u a → F1.HasType [] [] (test u) (.arr U U) := by
  constructor
  · intro all u a h
    exact (first_iff (Nat.eq_zero_of_le_zero (source_scope h))).mpr (all u ⟨[],[],a,by simp,h⟩)
  · intro each
    apply collapse_iff_canonical.mpr
    intro u a h
    have sc := Nat.eq_zero_of_le_zero (source_scope h)
    exact (canonical_first_iff sc).mpr ((first_iff sc).mp (each h))

/-- A one-argument head use λr.r s. Shifting s excludes any use of r inside it. -/
def oneArg (s : Term) : Term := .lam (.app (.var 0) (Subject.rename Nat.succ s))

/-- At zero arguments λr.r already has the prescribed type. -/
theorem zero_args : F1.HasType [] [] Term.identity (.arr U U) := .lam (uk []) (.var rfl (uk []))

/-- The single normal argument is forced to be the literal identity. -/
theorem one_arg_rigid (norm : redexes s = 0) (src : HasType [] [] (oneArg s) (.arr U U)) :
    s = Term.identity := by
  have path : Subject.Steps (.app (oneArg s) Term.identity) s := by
    apply Subject.Steps.cons (.beta _ _)
    change Subject.Steps (.app Term.identity (Subject.inst (Subject.rename Nat.succ s) Term.identity)) s
    rw [SpliceOmega.inst_rename]
    exact .cons (.beta _ _) (.refl _)
  have hs : HasType [] [] s U := SpliceOmega.typing_steps (.app src (F1.Embedding.hasType_embed (id_first _ _))) (by simp) path
  exact NormalProducer.normal_at_identity hs norm

/-- Every admitted normal one-argument head use retains the prescribed U→U. -/
theorem one_arg (norm : redexes s = 0) (src : HasType [] [] (oneArg s) (.arr U U)) :
    F1.HasType [] [] (oneArg s) (.arr U U) := by
  rw [one_arg_rigid norm src]
  have r : F1.HasType [] [U] (.var 0) U := .var rfl (uk _)
  have atU : F1.HasType [] [U] (.var 0) (.arr U U) := .inst r (uk _)
  exact .lam (uk _) (.app atU (id_first _ _))

/-- Normality gives some typing even for the loop payload, but its exact U→U
judgment would type that same untypable loop. -/
theorem loop_control : F1.Typable (test (.app Term.selfApp Term.selfApp)) ∧
    ¬ F1.HasType [] [] (test (.app Term.selfApp Term.selfApp)) (.arr U U) :=
  ⟨normal_typable (shape (u := .app Term.selfApp Term.selfApp) (by decide)).2.1,
   fun h => HeadNormalization.loop_not_typable ((first_iff (by decide)).mp h)⟩

end FrontierResearch.Lowering.IdentityOperator
