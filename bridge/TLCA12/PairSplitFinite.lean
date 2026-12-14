import TLCA12.PairSplitBoundary

/-! On a finite graph it suffices, and is necessary, to meet every cycle. -/
namespace TLCA12.Offset.PairSplit
open FomegaCollapse Scheme PairShape Network

variable {K : List Kind} {r : Nat} {s t : KSub K K}
  {X V E : Type} {G : Diagram V E X} {p : V → Option Tm}
  {A : V → Con K .star} {B : E → Con K .star}
  {P Q : Con K .star} {S : V → Prop} {v : V} {e : E} {i j n : Nat}

private theorem ordered {d : V → List V} {past todo : List V}
    (plan : Plan d past todo) {U : V → Prop}
    (back : ∀ v, U v → ∃ u ∈ d v, U u) (off : ∀ v ∈ past, ¬ U v) :
    ∀ v ∈ todo, ¬ U v := by
  induction todo generalizing past with
  | nil => simp
  | cons v rest ih =>
    have notv : ¬ U v := by
      intro hv
      obtain ⟨u,e,h⟩ := back v hv
      exact off _ (plan.2.1 u e) h
    have step := ih plan.2.2 (by
      intro u hu
      rcases List.mem_cons.mp hu with rfl|h
      · exact notv
      · exact off u h)
    intro u hu
    rcases List.mem_cons.mp hu with rfl|h
    · exact notv
    · exact step u h

theorem finite_iff [DecidablePred S] (fin : FiniteGraph V) :
    After G S ↔ Acyclic (fun v => (G.d v).filter fun u => decide (¬ S u)) := by
  let d v := (G.d v).filter fun u => decide (¬ S u)
  constructor
  · rintro ⟨k,h⟩ v ⟨n,w⟩
    have bound {a b : V} {i : Nat} (p : Walk d a b i) : k a + i ≤ k b := by
      induction p with
      | nil => exact Nat.le_refl _
      | snoc _ e ih =>
        obtain ⟨m,u⟩ := List.mem_filter.mp e
        exact Nat.lt_of_le_of_lt ih (h _ _ m (of_decide_eq_true u))
    have := bound w
    omega
  · intro ac
    apply Classical.byContradiction
    intro bad
    obtain ⟨U,⟨v,hv⟩,back⟩ := endless_iff.mp bad
    obtain ⟨xs,plan,all⟩ := schedule fin ac
    refine ordered plan (U := U) ?_ (by simp) v (all v) hv
    intro u hu
    obtain ⟨w,e,a⟩ := (back u hu).2
    exact ⟨w,List.mem_filter.mpr ⟨e,decide_eq_true (back w a).1⟩,a⟩

end TLCA12.Offset.PairSplit
