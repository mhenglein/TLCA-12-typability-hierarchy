import FrontierResearch.Lowering.AlgebraTyping
import FrontierResearch.Lowering.SchemeObservation
import FrontierResearch.Lowering.TreeInterpretation

/-! Use a represented finite-state machine to give a closed producer one
proper output type per distinct constructor input. This file links the
machine's equations to the typing derivation of the unchanged subject. -/
namespace FrontierResearch.Lowering.FiniteClassifier

open Problem5 Problem5.Omega MonomorphicObservation ProofAlgebra
open SchemeObservation ObserverPairs LocalColumns

/-- The equations needed of a constructor implementation of one finite
table. The observer receives a function, runs it on a fixed seed and reads
its state with the supplied answers. The answers may be open proper types. -/
structure Machine (n : Nat) (leaf : Fin n) (op : Fin n → Fin n → Fin n) where
  alg : Algebra
  seed : Ty
  carries : Ty → Fin n → Prop
  start : carries seed leaf
  step : ∀ {x y i j}, carries x i → carries y j → carries (.app (.app alg.arrow x) y) (op i j)
  convert : ∀ {x y i}, Conv x y → carries y i → carries x i
  reader : (Fin n → Ty) → Ty
  kind_reader : ∀ {d v}, (∀ i, HasKind d (v i) .star) → HasKind d (reader v) (lift alg Finite.highKind)
  read : ∀ {f i} (v : Fin n → Ty), carries (.app f seed) i →
    Conv (.app alg.view (.app (reader v) f)) (v i)

/-- Any raw monomorphic inputs are allowed. Convertible inputs can be
repeated, provided their requested output types convert. -/
theorem at_outputs (machine : ∀ n leaf op, Machine n leaf op)
    {g answers : Fin n → Ty} (hk : ∀ i, HasKind [] (g i) Finite.unaryKind)
    (mono : ∀ i, ForallFree (g i)) (oe : Ordinary e) (he : HasKind (List.replicate n .star) e .star)
    (out : ∀ i, HasKind d (answers i) .star)
    (agree : ∀ i j, Conv (g i) (g j) → Conv (answers i) (answers j))
    (h : HasType [] [] m (source g e)) : HasType d [] m (e.subst (atIndex answers)) := by
  let trees := fun i => ObserverFamily.inputTree (hk i)
  let pool := TreeStates.stock trees
  let a := machine (pool.length + 1) (TreeStates.index pool (.var 0)) (TreeStates.branch pool)
  let v := TreeStates.output trees answers pool
  have spec (i) := ObserverFamily.input_spec (hk i) (mono i)
  have common (i j) (eq : trees i = trees j) : Conv (answers i) (answers j) := by
    apply agree
    apply (spec i).2.trans
    change Conv (.abs .star (trees i)) (g j)
    rw [eq]
    exact (spec j).2.sym
  have hits (i) : Conv (.app a.alg.view (.app (a.reader v) (tr a.alg (g i)))) (answers i) := by
    have state := TreeInterpretation.run_carries a.alg a.carries a.start a.step a.convert
      (spec i).1 (AlgebraTyping.tr_conv a.alg (spec i).2)
    rw [TreeStates.fold_index (spec i).1 pool (fun x hx => TreeStates.covers trees i hx)] at state
    exact (a.read v state).trans (TreeStates.output_at trees answers common i)
  exact read_scheme a.alg oe he (fun i => AlgebraTyping.tr_kind a.alg (hk i) [])
    (AlgebraTyping.visible_kind a.alg (fill_kind he (inputs_kind hk)) d)
    (a.kind_reader (fun i => TreeStates.output_kind trees answers pool i out)) out hits
    (AlgebraTyping.tr_typing a.alg h d)

/-- Pairwise nonconvertible inputs admit separately quantified answers,
including at negative occurrences or repeated occurrences in the pattern. -/
theorem closed_iff (machine : ∀ n leaf op, Machine n leaf op) {g : Fin n → Ty}
    (hk : ∀ i, HasKind [] (g i) Finite.unaryKind) (mono : ∀ i, ForallFree (g i))
    (distinct : ∀ i j, Conv (g i) (g j) → i = j) (oe : Ordinary e)
    (he : HasKind (List.replicate n .star) e .star) :
    HasType [] [] m (source g e) ↔ HasType [] [] m (independent n e) := by
  constructor
  · intro h
    apply close_independent oe he
    exact at_outputs machine hk mono oe he
      (fun i => HasKind.var (by simp [i.isLt]))
      (fun i j cv => (distinct i j cv) ▸ Conv.refl) h
  · exact specialize hk

end FrontierResearch.Lowering.FiniteClassifier
