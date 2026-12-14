import TLCA12.PatternGraph
import TLCA12.SpanTestPeriod

/-! A first-order realization interprets every strict descent at a
fixed nonempty tree address, including descents through several links. -/
namespace TLCA12.Offset.Pattern
variable {V X Y : Type}
namespace Graph
variable {G : Graph V} {x y z a b c d : V} {i j k : Int}
open SpanTest.Tree

structure Model (G : Graph V) (w : Pair X) (A : V → SpanTest.Tree X) : Prop where
  fork : ∀ ⦃x a b⦄, G.fork x a b → A x = .arr (A a) (A b)
  ask : ∀ ⦃x y⦄, G.ask x y → SpanTest.Tree.act w.s (A x) = SpanTest.Tree.act w.t (A y)

namespace Model
variable {w : Pair X} {A : V → SpanTest.Tree X} (u : Model G w A)
include u

theorem left (h : G.fork x a b) : Loc w (A x) 0 [false] (A a) := by
  rw [u.fork h]
  exact At.loc _ (.left .root)

theorem right (h : G.fork x a b) : Loc w (A x) 0 [true] (A b) := by
  rw [u.fork h]
  exact At.loc _ (.right .root)

theorem link (h : G.Link x i y) : Same w (A x) i (A y) := by
  induction h with
  | same _ => exact Loc.refl _ _
  | @edge v z h =>
    apply Loc.make (i := 1) (j := 0) (by decide) (by decide) (by decide) (by decide)
    change At (SpanTest.Tree.act w.s (A v)) [] (SpanTest.Tree.act w.t (A z))
    rw [u.ask h]
    exact .root
  | rev _ e => exact e.symm
  | add _ _ l r => exact l.trans r
  | left _ a b e =>
    simpa using (u.left a).drop (q := []) (e.add (u.left b))
  | right _ a b e =>
    simpa using (u.right a).drop (q := []) (e.add (u.right b))

theorem down (h : G.Down x i y) : ∃ p, p ≠ [] ∧ Loc w (A x) i p (A y) := by
  induction h with
  | left h => exact ⟨_,by decide,u.left h⟩
  | right h => exact ⟨_,by decide,u.right h⟩
  | pre h _ i =>
    obtain ⟨p,f,a⟩ := i
    exact ⟨p,f,(u.link h).add a⟩
  | post _ h i =>
    obtain ⟨p,f,a⟩ := i
    exact ⟨p,f,by simpa using a.add (u.link h)⟩
  | add _ _ l r =>
    obtain ⟨p,f,a⟩ := l
    obtain ⟨q,_,b⟩ := r
    exact ⟨p++q,by cases p <;> simp_all,a.add b⟩

theorem aligned : G.Aligned := by
  intro x y i j k a b c
  obtain ⟨p,l,h⟩ := u.down a
  obtain ⟨_,_,e⟩ := u.down b
  obtain ⟨q,r,g⟩ := u.down c
  refine ⟨fun z => h.noOpposite l z e g r,?_⟩
  intro z
  have ne := h.neZero l
  by_cases pos : 0 < i
  · exact pos
  have := h.flip.noOpposite l (by omega) e.flip g.flip r
  omega

end Model

end Graph
end TLCA12.Offset.Pattern
