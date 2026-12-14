import TLCA12.PatternSupport
import TLCA12.PatternSolution

/-! Assemble exact typings from the finite list of required names. -/
namespace TLCA12.Offset.Pattern
open FomegaCollapse Scheme SpanTest
variable {V : Type} {K W : List Kind} {i : Kind} {xs : List V}
namespace Graph
variable {G : Graph V} {M r : Nat} {T : G.Table M}

theorem Table.realize (s : G.Safe) (fin : ∀ v, v ∈ xs) (initial : ∀ v, G.Free M v 0)
    (h : Fragment T.rules r) : G.Solution r := by
  obtain ⟨K,f,d,ok,ff,fd,c,u⟩ := h (T.needed xs)
  refine ⟨K,fun v => interpret f (T.val v 0),d true,d false,ok,
    fun v => foldFits ff _,fd _,fd _,c,?_,?_⟩
  · intro x a b e
    have q : G.ForkAt x 0 a b 0 := ⟨x,.same _,e⟩
    dsimp only
    rw [T.arrow (initial x) q]
    exact .refl _
  · intro x y e
    have q : G.Link x (1-0) y := .edge e
    dsimp only
    rw [T.equal q]
    apply (T.compare s y 0).sound (s := d) (f := f)
    · intro p a
      exact u p (List.mem_flatMap.mpr ⟨y,fin y,List.mem_append_left _ a⟩)
    · intro p a
      exact u p (List.mem_flatMap.mpr ⟨y,fin y,List.mem_append_right _ a⟩)

theorem Safe.one (s : G.Safe) (fin : ∀ v, v ∈ xs) : G.Solution 1 := by
  obtain ⟨M,h⟩ := s.initial fin
  obtain ⟨T⟩ := s.table fin M
  exact T.realize s fin h (Rules.fragments (T.levels s fin))

theorem Safe.zero (s : G.Safe) (fin : ∀ v, v ∈ xs) (a : G.Aligned) : G.Solution 0 := by
  obtain ⟨M,h⟩ := s.initial fin
  obtain ⟨T⟩ := s.table fin M
  exact T.realize s fin h (Rules.first (T.flat a))

end Graph
end TLCA12.Offset.Pattern
