import TLCA12.PatternSolution
import TLCA12.PatternAligned

/-! At order zero, read back the assigned types and substitutions
literally. No quantifier or arrow is lost on the way to trees. -/
namespace TLCA12.Offset.Pattern
open FomegaCollapse Scheme SpanTest
variable {V : Type} {K W : List Kind} {i : Kind} {xs : List V}
namespace Graph
variable {G : Graph V}

theorem Solution.aligned (h : G.Solution 0) : G.Aligned := by
  obtain ⟨K,f,s,t,d,g,fs,ft,c,a,b⟩ := h
  obtain ⟨w,u,v⟩ := asTrees d fs ft c
  let A := fun x => (onto (g x)).choose
  have l (x) : SpanTest.Tree.Closed 0 (A x) := (onto (g x)).choose_spec.1
  have r (x) : write (SpanTest.put K) (A x) = f x := (onto (g x)).choose_spec.2
  apply Model.aligned (w := w) (A := A)
  constructor
  · intro x y z h
    refine faithful (l x) ⟨l y,l z⟩ ?_
    change _ = Con.arr (write (SpanTest.put K) (A y)) (write (SpanTest.put K) (A z))
    rw [r,r,r]
    exact Spine.normal_unique (a h) (Spine.safe_of_fits (g x))
      (Spine.safe_of_fits ⟨g y,g z⟩)
  · intro x y h
    refine faithful ((SpanTest.Tree.closed_act u.1 _ _).mpr (l x))
      ((SpanTest.Tree.closed_act v.1 _ _).mpr (l y)) ?_
    rw [u.apply,v.apply,r,r]
    exact Spine.normal_unique (b h) (Spine.safe_of_fits ((g x).sub fs))
      (Spine.safe_of_fits ((g y).sub ft))

end Graph
end TLCA12.Offset.Pattern
