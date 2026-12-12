import FrontierResearch.Lowering.FreshAtomUsed
import FrontierResearch.Lowering.FreshAtomProbes
import FrontierResearch.Lowering.NonErasingControl

/-! An independent rendering of the raw context and positive and negative
controls for all three tests. -/
namespace FrontierResearch.Lowering.FreshAtomReview
open Problem5 Problem5.Omega SingleRedex
open FixedOperator (occurrences)
open IdentityOperator (U)

private abbrev k := Term.lam (.lam (.var 1))
private abbrev dup := Term.lam (.app (.var 0) (.var 0))
private abbrev inner := Term.app (.app (.var 2) (.var 1)) (.var 0)
private abbrev m := Term.lam (.lam inner)
private abbrev right := Term.lam
  (.app (.app k (.var 0))
    (.app (.app k (.lam (.app (.var 1) (.app (.var 1) (.var 0))))) m))
private abbrev left := Term.app
  (.app k (.app (.var 0) (.var 0))) (.app (.var 0) dup)
private abbrev j := Term.app (.lam left) right

example : j = FreshAtom.test FreshAtom.linearPayload := rfl
example : freeWidth j = 0 ∧ freeWidth m = 1 ∧ redexes m = 0 ∧
    occurrences 0 m = 1 ∧ occurrences 0 (.lam inner) = 1 ∧ occurrences 0 inner = 1 :=
  by decide

example : F1.HasType [] [] j (FreshAtom.poly (FreshAtom.poly U)) := FreshAtom.linear_accepted

/- Removing the second call allows x : A → A, for an actual fresh atom A. -/
private abbrev A := Ty.var 0
example : F1.HasType [.star] [.arr A A] (.lam (.app (.var 1) (.var 0))) (.arr A A) :=
  .lam (.var rfl) (.app (.var rfl (.arr (.var rfl) (.var rfl))) (.var rfl (.var rfl)))

example (t : Ty) : ¬ HasType [.star] [.arr A A] m t :=
  FreshAtom.linear_impossible (i := 0) (by rfl)
example (t : Ty) : ¬ F1.HasType [.star] [.arr A A] FreshAtom.payload t :=
  fun h => FreshAtom.impossible (i := 0) (by rfl) (F1.Embedding.hasType_embed h)

/- The outside binder appears under two different binders in the first
type. In the second type the outer quantifier is unused. -/
example : FreshAtomUsed.used (.all .star (.all .star
    (.app (.abs .star (.arr (.var 2) (.var 1))) (.var 0)))) = true := by decide
example : FreshAtomUsed.used (.all .star (.all .star (.arr (.var 0) (.var 0)))) = false :=
  by decide
example : FreshAtomUsed.used FreshAtom.scheme = false ∧
    FreshAtomUsed.used FreshAtomUsed.scheme = true := by decide
example : ∃ t, FreshAtomUsed.Checked [] [] j t ∧ F1.HasType [] [] j t ∧
    FreshAtomUsed.used t = true :=
  ⟨_,FreshAtomUsed.accepted,FreshAtomUsed.accepted.first,FreshAtomUsed.accepted.result⟩

private def add (u b : Term) := Term.app (.app k b) (.app (.var 0) (.app k u))
private def two := Term.app (.lam (add k (add Term.identity left))) right
example : FreshAtomProbes.test [] = j := rfl
example : FreshAtomProbes.test [k,Term.identity] = two := rfl
private theorem both : F1.Typable two := by
  apply (FreshAtomProbes.probes_iff (us := [k,Term.identity]) (by simp <;> decide)).mpr
  intro u mem
  rcases List.mem_cons.mp mem with rfl | one
  · exact ⟨[],[],_,trivial,by simp,IdentityOperator.k_first [] []⟩
  · have eq := List.mem_singleton.mp one
    subst u
    exact ⟨[],[],_,trivial,by simp,IdentityOperator.id_first [] []⟩

example : F1.Typable Term.identity :=
  FreshAtomProbes.extract (us := [k,Term.identity]) both _ (by simp)
example : ¬ F1.Typable (FreshAtomProbes.test [k,NonErasingControl.original]) := by
  intro h
  exact NonErasingControl.original_not_typable (FreshAtomProbes.extract h _ (by simp))

end FrontierResearch.Lowering.FreshAtomReview
