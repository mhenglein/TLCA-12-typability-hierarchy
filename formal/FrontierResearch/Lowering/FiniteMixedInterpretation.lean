import FrontierResearch.Lowering.MixedProbe
import FrontierResearch.Lowering.MonomorphicPoint
import FrontierResearch.Lowering.ObserverFamily

/-! Several fixed arrow trees use the same H as the family H(λZ.X).
The target's first variable S denotes that family. Each following proper
variable denotes one fixed call, and all outer variables retain their meanings. -/
namespace FrontierResearch.Lowering.FiniteMixedInterpretation
open Problem5 Problem5.Omega ConversionCore MonomorphicObservation

def rest (trees : List Ty) (tail : List Kind) : List Kind :=
  List.replicate trees.length .star ++ tail

def interpret (trees : List Ty) : Nat → Ty
  | 0 => ConstantQueries.backwardHead (.var 0)
  | j+1 =>
    match trees[j]? with
    | some t => .app (.var 0) (.abs .star t)
    | none => .var (j - trees.length + 1)

theorem valid (trees : List Ty) (ht : ∀ t ∈ trees, ArrowTree t) (tail : List Kind) :
    LocalSubstitution.Valid (Rigid.unary :: rest trees tail) (Rigid.high :: tail) (interpret trees) := by
  intro i k hi
  cases i with
  | zero =>
    cases hi
    exact .abs (.app (.var (i := 1) rfl) (.abs (.var (i := 1) rfl)))
  | succ j =>
    change (List.replicate trees.length .star ++ tail)[j]? = some k at hi
    cases look : trees[j]? with
    | some t =>
      have lt := (List.getElem?_eq_some_iff.mp look).1
      have eq : k = .star := by simpa [List.getElem?_append,lt] using hi.symm
      subst k
      simp only [interpret,look]
      exact .app (.var rfl) (ProducersSyntax.omega_closed (constructor_kind (ht _ (List.mem_of_getElem? look))))
    | none =>
      have le := List.getElem?_eq_none_iff.mp look
      have htail : tail[j - trees.length]? = some k := by
        simpa [List.getElem?_append,Nat.not_lt.mpr le] using hi
      simp only [interpret,look]
      exact .var (i := j - trees.length + 1) htail

/-- Under the probe the fixed call becomes S applied to a tree of fresh leaves. -/
theorem measure_fixed {trees : List Ty} {j : Nat} {t : Ty} (look : trees[j]? = some t) (ht : ArrowTree t) :
    Conv ((interpret trees (j+1)).subst MixedProbe.probe)
      (.app (.var 0) (MonomorphicPoint.fillAt t (.var 1))) := by
  simp only [interpret,look,Ty.subst]
  change Conv (.app (MixedProbe.probe 0) ((Ty.abs .star t).subst MixedProbe.probe)) _
  rw [Shared.closed_omega_sub (constructor_kind ht)]
  apply Conv.beta.trans
  exact .app .refl .beta

theorem first_context (trees : List Ty) (ctx : F1.FirstContext tail) :
    F1.FirstContext (Rigid.unary :: rest trees tail) := by
  refine ⟨inferInstance,?_⟩
  unfold rest
  generalize trees.length = n
  induction n with
  | zero => exact ctx
  | succ n ih =>
    simpa only [List.replicate_succ,List.cons_append] using
      (show F1.FirstContext (.star :: (List.replicate n .star ++ tail)) from ⟨inferInstance,ih⟩)

end FrontierResearch.Lowering.FiniteMixedInterpretation
