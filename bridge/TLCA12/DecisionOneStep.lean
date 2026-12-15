import TLCA12.DecisionLinkPrice
import TLCA12.DecisionDescent
import TLCA12.DecisionCache

/-! One descent can use any one of the listed forks. -/
namespace TLCA12.Offset.Pattern.Decision
variable {V : Type} {x y z a b c d v u : V} {i j k l : Int}

def Price.collect (xs : List V) (f : V → Price) :=
  xs.foldr (fun x p => (f x).either p) .empty

theorem Best.collect {P : V → Language} {f : V → Price} {s : Bool}
    (xs : List V) (h : ∀ v, Best s (P v) (f v)) :
    Best s (fun k => ∃ v ∈ xs, P v k) (Price.collect xs f) := by
  induction xs with
  | nil => simp [Price.collect,Best,Price.allows]
  | cons v xs ih =>
    apply ((h v).either ih).congr
    intro k
    simp

namespace Input
variable [DecidableEq V] {D : Input V}

def one (D : Input V) (s : Bool) (T : Tags V) : Table V :=
  fun x y => Price.collect D.forks fun p =>
    ((T x p.1).price s).plus (((T p.2.1 y).price s).either ((T p.2.2 y).price s))

theorem first (fin : D.Full) (s : Bool) : Exact s (Step D.graph) (D.one s D.links) := by
  intro x y
  have e := Best.collect D.forks fun p =>
    (link_best fin s x p.1).plus ((link_best fin s p.2.1 y).either (link_best fin s p.2.2 y))
  apply e.congr
  intro k
  constructor
  · rintro ⟨⟨a,b,c⟩,q,i,j,l,r|r,rfl⟩
    · exact ⟨a,b,i,j,l,⟨c,.inl q⟩,r,rfl⟩
    · exact ⟨a,c,i,j,l,⟨b,.inr q⟩,r,rfl⟩
  · rintro ⟨a,b,i,j,l,⟨c,q|q⟩,r,rfl⟩
    · exact ⟨(a,b,c),q,i,j,l,.inl r,rfl⟩
    · exact ⟨(a,c,b),q,i,j,l,.inr r,rfl⟩

def stages (vs : List V) (t : Table V) : List V → Rows V Price
  | [] => tab vs t
  | v :: xs => tab vs (update (lookup .empty (stages vs t xs)) v)

theorem stages_eq {vs : List V} (fin : ∀ v, v ∈ vs) (t : Table V) (xs : List V) :
    lookup .empty (stages vs t xs) = compute t xs := by
  induction xs with
  | nil => exact store.eq fin _ _
  | cons v xs ih =>
    rw [stages,compute,ih.symm]
    exact store.eq fin _ _

def limits (D : Input V) (s : Bool) (T : Tags V) :=
  lookup .empty (stages D.vertices (D.one s T) D.vertices)

theorem allWalks (fin : D.Full) (s : Bool) (x y : V) :
    Best s (fun k => D.graph.Down x k y) (D.limits s D.links x y) := by
  rw [limits,stages_eq fin]
  exact ((Exact.compute (first fin s) D.vertices x y)).congr (fun _ => elim_iff fin)

end Input
end TLCA12.Offset.Pattern.Decision
