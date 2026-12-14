import TLCA12.DecisionAllLinks
import TLCA12.DecisionLoop

/-! If we know two shifts from x to y, we can pay any budget
in either orientation. The other shifts need not be consecutive. -/
namespace TLCA12.Offset.Pattern.Decision
variable {V : Type} {x y z a b c d v u : V} {i j k l : Int}

namespace Period
variable {G : Graph V}

theorem can_repeat (h : Star (fun i => G.Link x i x) j) : G.Link x j x := by
  induction h with
  | nil => exact .same _
  | cons e _ ih => exact e.add ih

theorem unlimited (b : Bool) (h : G.Link x i x) (n : i ≠ 0)
    (p : G.Link x k y) (a : Int) : ∃ d, G.Link x d y ∧ weight b d ≤ a := by
  have dec : ∃ r, G.Link x r x ∧ weight b r ≤ -1 := by
    by_cases v : weight b i ≤ -1
    · exact ⟨_,h,v⟩
    · exact ⟨_,h.rev,by cases b <;> simp [weight] at * <;> omega⟩
  obtain ⟨r,e,g⟩ := dec
  obtain ⟨j,f,z⟩ := repeatTo (P := fun l => G.Link x l x) e g (weight b k - a).toNat
  exact ⟨_,(can_repeat f).add p,by rw [weight.add];omega⟩

end Period

def Tag.price (b : Bool) : Tag → Price
  | .absent => .empty
  | .single i => .fixed (weight b i)
  | .many => .unbounded

namespace Input
variable [DecidableEq V] {D : Input V} {T : Tags V}

theorem link_best (fin : D.Full) (s : Bool) (x y : V) :
    Best s (fun k => D.graph.Link x k y) ((D.links x y).price s) := by
  have sound := link_sound fin x y
  have cover := fun i (h : D.graph.Link x i y) => covers fin h
  intro a
  cases e : D.links x y <;> rw [e] at sound cover
  · exact ⟨False.elim, fun ⟨i,h,_⟩ => (cover i h).elim⟩
  · rename_i i
    refine ⟨fun t => ⟨i,sound,t⟩,?_⟩
    rintro ⟨j,h,d⟩
    have eq : j = i := cover _ h
    subst j;exact d
  · refine ⟨fun _ => ?_,fun _ => trivial⟩
    obtain ⟨i,h,_⟩ := sound 0
    obtain ⟨j,f,n⟩ := sound i
    exact Period.unlimited s (h.add f.rev) (by omega) h a

end Input
end TLCA12.Offset.Pattern.Decision
