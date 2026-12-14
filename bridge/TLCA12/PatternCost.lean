import TLCA12.PatternFew
import TLCA12.PatternMinimum

/-! Sum the numbers of visible arrow nodes over all pairs. -/
namespace TLCA12.Offset.Pattern
open FomegaCollapse Scheme SpanTest
variable {V X : Type} {K W : List Kind} {i : Kind} {xs : List V}
namespace Pairs
variable {ps : Pairs X} {r : Nat} {a b : Form X}

def cost (ps : Pairs X) := (ps.map (fun q => count q.1 + count q.2)).sum

def internal : Form X → Bool
  | .hole _ => false
  | .arr _ _ => true

theorem parts_count (a : Form X) : a.parts.countP internal = count a := by
  induction a with
  | hole x => rfl
  | arr a b i j =>
    simp only [Form.parts,List.countP_append,List.countP_cons,internal,↓reduceIte,i,j,count]
    omega

theorem cost_eq (ps : Pairs X) : (ps.nodes.filter internal).length = ps.cost := by
  rw [← List.countP_eq_length_filter]
  unfold nodes cost
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.flatMap_cons,List.countP_append,parts_count,List.map_cons,List.sum_cons,ih]

theorem unique {xs : List X} (h : xs.length < 2) (x y : X) (a : x ∈ xs) (b : y ∈ xs) :
    x = y := by
  cases xs with
  | nil => cases a
  | cons w xs =>
    cases xs with
    | nil => exact (List.mem_singleton.mp a).trans (List.mem_singleton.mp b).symm
    | cons z xs => simp at h; omega

theorem align (m : ps.cost < 2) (h : ps.graph.Safe) : ps.graph.Aligned := by
  have appears (v : ps.Vertex) (e : ps.graph.Branch v) : v.val ∈ ps.nodes.filter internal := by
    obtain ⟨a,b,g⟩ := e
    change v.val = .arr a.val b.val at g
    exact List.mem_filter.mpr ⟨v.property,by rw [g];rfl⟩
  rw [← cost_eq] at m
  exact h.uniqueBranch (fun v w p q => Subtype.ext (unique m _ _ (appears v p) (appears w q)))

def double : Pairs Bool :=
  [(.hole true,.arr (.hole false) (.hole true)),(.arr (.hole false) (.hole false),.hole false)]

theorem double_iff : double.Solvable r ↔ Test left right r := by
  unfold double left right
  rw [exposed]
  constructor
  · rintro ⟨K,f,s,t,d,ok,l,g,c,h⟩
    refine ⟨K,f,s,t,d,ok,l,g,c,?_⟩
    intro a b e
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp e)
    exact arrow.mpr ⟨h _ _ List.mem_cons_self,h _ _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩
  · rintro ⟨K,f,s,t,d,ok,l,g,c,h⟩
    refine ⟨K,f,s,t,d,ok,l,g,c,?_⟩
    obtain ⟨p,q⟩ := arrow.mp (h _ _ List.mem_cons_self)
    intro a b e
    rcases List.mem_cons.mp e with u|u
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj u
      exact p
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp u)
      exact q

theorem twoArrows : double.cost = 2 ∧ double.Solvable 1 ∧ ¬double.Solvable 0 :=
  ⟨rfl,double_iff.mpr minimum.1,fun e => minimum.2.1.2 (double_iff.mp e)⟩

end Pairs
end TLCA12.Offset.Pattern
