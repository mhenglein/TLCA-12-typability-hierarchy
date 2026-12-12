import FrontierResearch.Lowering.ProbeSingle
import FrontierResearch.Lowering.TermCandidates
import FrontierResearch.Lowering.IdentityOperator

/-! A single use of each exposed parameter suffices to test Q166.
The inner application stays intact in the forward typing. -/
namespace FrontierResearch.Lowering.ProbeSingleRedex

open Problem5 Problem5.Omega Subject SubjectPreservation
open SingleRedex FixedOperator ProbePadding
open ObserverVariable (K W)
open IdentityOperator (U id_first k_first)
open ProjectionGuard (operator)

/-- In the scope of z and y use z P K y, weakening P under z. -/
def spine (p : Term) : Term :=
  .app (.app (.app (.var 0) (rename Nat.succ p)) K) (.var 1)

def run (p : Term) : Term := .app (.lam (spine p)) Term.identity
def wrap (p : Term) : Term := .lam (run p)

theorem shape (closed : freeWidth p = 0) (norm : redexes p = 0) :
    freeWidth (wrap p) = 0 ∧ redexes (wrap p) = 1 ∧
    occurrences 0 (spine p) = 1 ∧ occurrences 0 (run p) = 1 ∧
    ProbeSingle.test (wrap p) = false := by
  have eq := IdentityOperator.ren_same p Nat.succ (by intro i hi; omega)
  have z := OneUnusedSplice.no_far_use p 0 (by omega)
  have y := OneUnusedSplice.no_far_use p 1 (by omega)
  unfold wrap run spine
  rw [eq]
  refine ⟨?_,?_,?_,?_,?_⟩
  · simp [freeWidth,Term.identity,Term.kestrel,closed]
  · change 1 + (0 + (0 + (0 + 0 + redexes p) + 0) + 0) + 0 = 1
    rw [norm]
  · simp [occurrences,Term.kestrel,z]
  · simp [occurrences,Term.kestrel,Term.identity,y]
  · simp [ProbeSingle.test,ProbeSingle.allowed,ProbeSingle.check,ProbeSingle.accepts,
      ProbeSingle.push]

private theorem beta_copy (m : Term) :
    inst (rename (upRen Nat.succ) m) (.var 0) = m := by
  unfold inst
  rw [TermCandidates.subst_rename]
  have eq : (fun i => one (.var 0) (upRen Nat.succ i)) = Term.var := by
    funext i
    cases i <;> rfl
  rw [eq]
  have h := SpliceOmega.inst_rename m Term.identity
  rw [inst,TermCandidates.subst_rename] at h
  exact h

/-- Place the lambda in the extra y slot before applying the guard.
For a closed input the weakening does nothing. -/
def encode (b : Term) := operator (rename Nat.succ (.lam b))

theorem exposes (b : Term) : Steps (wrap (encode b)) (.lam b) := by
  apply Steps.under_lam
  apply Steps.cons (.beta _ _)
  change Steps (.app (.app (.app Term.identity
    (inst (rename Nat.succ (encode b)) Term.identity)) K) (.var 0)) b
  rw [SpliceOmega.inst_rename]
  apply Steps.cons (.left (.left (.beta _ _)))
  have path := ProjectionGuard.closedTest_reduces (rename Nat.succ (.lam b))
  apply Steps.trans (path.under_app (.refl (.var 0)))
  apply Steps.cons (.beta _ _)
  rw [beta_copy]
  exact .refl _

private theorem build (h : F1.HasType d g m t) (eq : m = .lam b) :
    F1.HasType d g (wrap (encode b)) t := by
  induction h with
  | var | app => cases eq
  | @lam d a g m c ha old _ =>
    cases eq
    have source := F1.HasType.lam ha old
    have p := ProjectionGuard.operator_first (typing_weaken_head source a)
    have id := id_first d (a :: g)
    have ku := F1.Boundary.typing_is_proper id
    have z := F1.HasType.inst (F1.HasType.var (g := U :: a :: g) (i := 0) rfl ku)
      (F1.Boundary.typing_is_proper p)
    have passed := F1.HasType.app z (typing_weaken_head p U)
    have applied := F1.HasType.app passed (k_first _ _)
    exact .lam ha (.app (.lam ku (.app applied (.var (i := 1) rfl ha))) id)
  | gen _ ih => exact .gen (ih eq)
  | inst _ k ih => exact .inst (ih eq) k
  | conv _ cv k ih => exact .conv (ih eq) cv k

/-- Keep the same declaration context and the exact result, even for
open inputs with type operations above the lambda rule. -/
theorem exact_iff (wf : WellFormed d g) :
    F1.HasType d g (wrap (encode b)) t ↔ F1.HasType d g (.lam b) t :=
  ⟨fun h => typing_steps h wf (exposes b),fun h => build h rfl⟩

theorem fits_iff (wf : WellFormed d g) :
    Fits r d g (wrap (encode b)) ↔ Fits r d g (.lam b) := by
  simp only [Fits,exact_iff wf]

theorem payload (h : Fits r [] [] (.lam b)) :
    freeWidth (encode b) = 0 ∧ redexes (encode b) = 0 := by
  obtain ⟨_,ht,_⟩ := h
  have ho := F1.Embedding.hasType_embed ht
  have scope := source_scope ho
  have eq := IdentityOperator.ren_same (.lam b) Nat.succ (by
    intro i hi
    simp at scope
    omega)
  unfold encode
  rw [eq]
  exact ⟨ProjectionGuard.operator_closed ho,ProjectionGuard.guard_normal _ _ _⟩

/-- The question in Q166. An empty term context already enforces closedness. -/
def One (v : Term) : Prop := ∀ r, Fits r [] [] v →
  ∃ j, F1.FirstKind j ∧ Fits [j] [] [] v

theorem reduction : (∀ b, One (.lam b)) ↔
    (∀ p, freeWidth p = 0 → redexes p = 0 → One (wrap p)) := by
  constructor
  · exact fun all p _ _ => all (run p)
  · intro small b r h
    obtain ⟨cl,norm⟩ := payload h
    have wf : WellFormed [] [] := by simp [WellFormed]
    obtain ⟨j,hj,out⟩ := small _ cl norm r ((fits_iff wf).mpr h)
    exact ⟨j,hj,(fits_iff wf).mp out⟩

end FrontierResearch.Lowering.ProbeSingleRedex
