import FrontierResearch.Lowering.IdentityOperator
import FrontierResearch.Lowering.SingleUseReduction

/-! A single root redex with the literal identity as operand suffices for
the whole open problem at any fixed positive number of parameter occurrences. -/
namespace FrontierResearch.Lowering.TwoUseTest

open Problem5 Problem5.Omega Subject FixedResultReduction FixedOperator SingleRedex
open ObserverVariable (W K)
open IdentityOperator (U id_first k_first)

/-- A variable applied to itself in a right-nested chain, with n+1 occurrences. -/
def head : Nat → Term
  | 0 => .var 0
  | n+1 => .app (.var 0) (head n)

/-- For n=1 this is ((z z) p) K. Shifting p prevents capture. -/
def body (n : Nat) (p : Term) : Term :=
  .app (.app (head n) (Subject.rename Nat.succ p)) K

def test (n : Nat) (p : Term) : Term := .app (.lam (body n p)) Term.identity

private theorem head_shape (n : Nat) :
    occurrences 0 (head n) = n+1 ∧ freeWidth (head n) = 1 ∧ redexes (head n) = 0 := by
  induction n with
  | zero => decide
  | succ n ih =>
    change 1 + occurrences 0 (head n) = _ ∧ max 1 (freeWidth (head n)) = 1 ∧ 0 + 0 + redexes (head n) = 0
    rw [ih.1, ih.2.1, ih.2.2]
    omega

private theorem head_app_redexes (n : Nat) (v : Term) :
    redexes (.app (head n) v) = redexes (head n) + redexes v := by
  cases n <;> change 0 + _ + _ = _ + _ <;> rw [Nat.zero_add]

/-- The counts are about the input syntax, before it computes. -/
theorem shape (n : Nat) (closed : freeWidth p = 0) (normal : redexes p = 0) :
    freeWidth (test n p) = 0 ∧ redexes (test n p) = 1 ∧ occurrences 0 (body n p) = n+1 := by
  have shift := IdentityOperator.ren_same p Nat.succ (by intro i hi; omega)
  have far := OneUnusedSplice.no_far_use p 0 (by omega)
  obtain ⟨count,scope,norm⟩ := head_shape n
  unfold test body
  rw [shift]
  refine ⟨?_, ?_, ?_⟩
  · simp [freeWidth, scope, closed, K, Term.kestrel, Term.identity]
  · change 1 + (0 + redexes (.app (head n) p) + 0) + 0 = 1
    rw [head_app_redexes, norm, normal]
  · change occurrences 0 (head n) + occurrences 0 p + 0 = n+1
    simp [count, far]

private theorem head_first (n : Nat) (d : List Kind) (g : List Ty) :
    F1.HasType d (U :: g) (head n) U := by
  have ku := F1.Boundary.typing_is_proper (id_first d g)
  have z : F1.HasType d (U :: g) (.var 0) U := .var rfl ku
  induction n with
  | zero => exact z
  | succ n ih => exact .app (.inst z ku) ih

private theorem source (n : Nat) (op : HasType [] [] p (.arr W W)) :
    HasType [] [] (test n p) W := by
  have hk := k_first [] [U]
  have kw := F1.Boundary.typing_is_proper hk
  have ku := F1.Boundary.typing_is_proper (id_first [] [])
  have h := F1.HasType.inst (head_first n [] []) (F1.HasKind.arr kw kw)
  have lifted : HasType [] [U] (Subject.rename Nat.succ p) (.arr W W) :=
    SpliceOmega.typing_rename op Nat.succ (fun {_ _} look => by simp at look)
  exact .app (.lam (F1.Embedding.hasKind_embed ku)
    (.app (.app (F1.Embedding.hasType_embed h) lifted) (F1.Embedding.hasType_embed hk)))
    (F1.Embedding.hasType_embed (id_first [] []))

private theorem head_reduces (n : Nat) : Steps (Subject.inst (head n) Term.identity) Term.identity := by
  induction n with
  | zero => exact .refl _
  | succ n ih => exact .cons (.beta _ _) ih

/-- Three stages expose the original projection call. Contract the outside,
reduce the chain of identities to I, then apply I to p. -/
theorem exposes (n : Nat) (p : Term) : Steps (test n p) (.app p K) := by
  apply Steps.cons (.beta _ _)
  change Steps (.app (.app (Subject.inst (head n) Term.identity)
    (Subject.inst (Subject.rename Nat.succ p) Term.identity)) K) _
  rw [SpliceOmega.inst_rename]
  apply Steps.trans (((head_reduces n).under_app (.refl p)).under_app (.refl K))
  exact .cons (.left (.beta _ _)) (.refl _)

private theorem restore_test (h : F1.HasType d g m t) (eq : m = .app p K) (n : Nat) :
    F1.HasType d g (test n p) t := by
  induction h with
  | var _ _ | lam _ _ _ => cases eq
  | @app d g f a b u hf hx _ _ =>
    cases eq
    have ku := F1.Boundary.typing_is_proper (IdentityOperator.id_first d g)
    have f := SubjectPreservation.typing_weaken_head hf Rigid.unitTy
    have x := SubjectPreservation.typing_weaken_head hx Rigid.unitTy
    have atF := F1.HasType.inst (head_first n d g) (F1.Boundary.typing_is_proper hf)
    exact .app (.lam ku (.app (.app atF f) x)) (IdentityOperator.id_first _ _)
  | gen _ ih => exact .gen (ih eq)
  | inst _ k ih => exact .inst (ih eq) k
  | conv _ cv k ih => exact .conv (ih eq) cv k

/-- The fixed wrapper preserves and reflects every F₁ typing of the exposed
projection call, for arbitrary open operands and every positive use count. -/
theorem exact_test_iff (n : Nat) (ctx : SubjectPreservation.WellFormed d g) :
    F1.HasType d g (test n p) t ↔ F1.HasType d g (.app p K) t :=
  ⟨fun h => SubjectPreservation.typing_steps h ctx (exposes n p), fun h => restore_test h rfl n⟩

/-- The target can choose its context and result type. The equivalence is
for each fixed n, including one occurrence (n=0) and two (n=1). -/
theorem collapse_iff (n : Nat) : (∀ m, Omega.Typable m → F1.Typable m) ↔
    ∀ p, freeWidth p = 0 → redexes p = 0 → NonErasingControl.nonErasing p = true →
      HasType [] [] p (.arr W W) → F1.Typable (test n p) := by
  constructor
  · exact fun all p _ _ _ op => all _ ⟨[],[],W,by simp,source n op⟩
  · intro each
    apply collapse_iff_applications.mpr
    intro p sc norm use op
    obtain ⟨d,g,t,ctx,wf,h⟩ := each p sc norm use op
    exact ⟨d,g,t,ctx,wf,SubjectPreservation.typing_steps h wf (exposes n p)⟩

/-- Zero is the sharp lower boundary for this root-redex question. Every
normal body that ignores the identity operand gives an F₁-typable application,
including open bodies. No source typing is required. -/
theorem zero_uses (normal : redexes b = 0) (no : occurrences 0 b = 0) :
    F1.Typable (.app (.lam b) Term.identity) := by
  have normal' : redexes (Subject.rename (LinearExpansion.eraseRen 0) b) = 0 :=
    (VariableSpine.redexes_rename b _).trans normal
  obtain ⟨d,g,t,ctx,wf,h⟩ := normal_typable normal'
  rw [← LinearExpansion.subst_unused b Term.identity 0 no] at h
  have typed := PolymorphicExpansion.unused h no U
  have identity := id_first d g
  exact ⟨d,g,t,ctx,wf,.app (.lam (F1.Boundary.typing_is_proper identity) typed) identity⟩

/-- The original typability implication restricted only by raw syntax. Each
input is a closed root application to I, with a normal body and k occurrences
of its parameter. There are no hypotheses on a separately typed operator. -/
def RootCase (k : Nat) : Prop :=
  ∀ b, freeWidth (.lam b) = 0 → redexes b = 0 → occurrences 0 b = k →
    Omega.Typable (.app (.lam b) Term.identity) → F1.Typable (.app (.lam b) Term.identity)

/-- Exact threshold for the syntactic class. The zero-use case always holds.
For each positive count it is equivalent to collapse for every open term. -/
theorem root_cases (k : Nat) :
    RootCase k ↔ k = 0 ∨ (∀ m, Omega.Typable m → F1.Typable m) := by
  cases k with
  | zero => exact ⟨fun _ => Or.inl rfl, fun _ b _ normal no _ => zero_uses normal no⟩
  | succ n =>
    constructor
    · intro restricted
      apply Or.inr
      apply (collapse_iff n).mpr
      intro p closed normal _ op
      obtain ⟨scope, one, count⟩ := shape n closed normal
      have bodyClosed : freeWidth (.lam (body n p)) = 0 := by
        change max (freeWidth (.lam (body n p))) 0 = 0 at scope
        simpa using scope
      have bodyNormal : redexes (body n p) = 0 := by
        change 1 + redexes (body n p) + 0 = 1 at one
        omega
      exact restricted _ bodyClosed bodyNormal count ⟨[],[],W,by simp,source n op⟩
    · rintro (impossible | all)
      · cases impossible
      · exact fun b _ _ _ h => all _ h

private theorem step_positive (e : Subject.Step m u) : 0 < redexes m := by
  induction e with
  | beta b v => change 0 < 1 + redexes b + redexes v; omega
  | lam _ ih => exact ih
  | left _ ih | right _ ih => simp only [redexes]; omega

/-- With at least two copies, the sole redex is already a stopping point of
the single-use reducer, although it exposes an arbitrary projection test. -/
theorem stopped (n : Nat) (closed : freeWidth p = 0) (normal : redexes p = 0) :
    SingleUseReduction.next? (test (n+1) p) = none := by
  obtain ⟨_,one,count⟩ := shape (n+1) closed normal
  have normBody : redexes (body (n+1) p) = 0 := by
    change 1 + redexes (body (n+1) p) + 0 = 1 at one
    omega
  apply (SingleUseReduction.next_none_iff _).mpr
  intro t e
  cases e with
  | beta _ _ once => omega
  | left inner =>
    have pos := step_positive (LinearExpansion.subject_step_of_linear inner)
    change 0 < redexes (body (n+1) p) at pos
    omega
  | right inner =>
    have pos := step_positive (LinearExpansion.subject_step_of_linear inner)
    change 0 < 0 at pos
    omega

end FrontierResearch.Lowering.TwoUseTest
