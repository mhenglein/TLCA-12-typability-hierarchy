import TLCA12.PairSplitStable

/-! Failure of the height condition gives a nonempty set of unmarked
vertices in which every vertex has an unmarked predecessor. -/
namespace TLCA12.Offset.PairSplit
open FomegaCollapse Scheme PairShape Network

variable {K : List Kind} {r : Nat} {s t : KSub K K}
  {X V E : Type} {G : Diagram V E X} {p : V → Option Tm}
  {A : V → Con K .star} {B : E → Con K .star}
  {P Q : Con K .star} {S : V → Prop} {v : V} {e : E} {i j n : Nat}

def RouteSet (G : Diagram V E X) (S U : V → Prop) :=
  (∃ v, U v) ∧ ∀ v, U v → ¬ S v ∧ ∃ u ∈ G.d v, U u

theorem endless_iff : ¬ After G S ↔ ∃ U, RouteSet G S U := by
  classical
  let d v := (G.d v).filter (fun u => decide (¬ S u))
  have eq : After G S ↔ Heights d := by
    simp only [After,Heights,d,List.mem_filter,decide_eq_true_eq,and_imp]
  rw [eq]
  constructor
  · intro h
    obtain ⟨R,⟨v,hv⟩,next⟩ := endless h
    obtain ⟨u,e,m⟩ := next v hv
    refine ⟨fun v => R v ∧ ¬ S v,⟨u,m,of_decide_eq_true (List.mem_filter.mp e).2⟩,?_⟩
    rintro w ⟨live,un⟩
    obtain ⟨z,g,j⟩ := next w live
    obtain ⟨a,b⟩ := List.mem_filter.mp g
    exact ⟨un,z,a,j,of_decide_eq_true b⟩
  · rintro ⟨U,⟨v,m⟩,step⟩ ⟨k,b⟩
    have bad (n : Nat) (u : V) (hu : U u) (e : k u = n) : False := by
      induction n using Nat.strongRecOn generalizing u with
      | ind n ih =>
        obtain ⟨w,a,g⟩ := (step u hu).2
        have h := b u w (List.mem_filter.mpr ⟨a,decide_eq_true (step w g).1⟩)
        exact ih _ (show k w < n by omega) w g rfl
    exact bad _ v m rfl

theorem obstruction (g : Common G p r s t A B) (c : Commute s t)
    (no : ¬ AtOrder r G.d p) :
    ∃ U, RouteSet G (fun v => Stable r t (A v)) U := by
  apply endless_iff.mp
  intro ok
  obtain ⟨_,proof⟩ := lower ok g c (fun _ x => x)
  exact no ⟨[],_,proof⟩

end TLCA12.Offset.PairSplit
