import TLCA12.RayTestCriterion

/-! Exact meaning of a height for any family of port inequalities.
The signed gain may drop before reaching a new maximum. -/
namespace TLCA12.Offset.RayTest
open FomegaCollapse Scheme Network Adapter WalkTest CrossTest PairShape.Probe

variable {X V E : Type} {D : Alphabet X} {G : Diagram V E X}
  {s t : List X} {p : List E} {e : E} {u v : V} {x : X} {i j n : Nat}

variable [DecidableEq X] {R : V → E → Prop}

def weight (G : Diagram V E X) (x : X) (e : E) : Int :=
  ((G.take e).count x : Int) - (G.give e).count x

inductive Gain (G : Diagram V E X) (x : X) (R : V → E → Prop) : V → Int → Prop
  | stop (v : V) : Gain G x R v 0
  | step {v : V} {e : E} {s : Int} :
      R v e → Gain G x R (G.src e) s → Gain G x R v (weight G x e + s)

def Bounds (G : Diagram V E X) (x : X) (R : V → E → Prop) (v : V) (k : Nat) :=
  ∀ z, Gain G x R v z → z ≤ k

theorem gains_iff :
    Solved G x R ↔ ∀ v, ∃ k, Bounds G x R v k := by
  constructor
  · rintro ⟨h,b⟩ v
    refine ⟨h v,?_⟩
    intro z g
    induction g with
    | stop => omega
    | step a _ ih =>
      have le := b _ _ a
      unfold Cost at le
      unfold weight
      omega
  · intro every
    obtain ⟨m,c⟩ := Classical.axiomOfChoice (fun v => leastNat (every v))
    refine ⟨m,?_⟩
    intro v e r
    have le := (c v).1 _ (.step r (.stop _))
    have b : Bounds G x R (G.src e) ((m v : Int) - weight G x e).toNat := by
      intro z h
      have := (c v).1 _ (.step r h)
      omega
    have h := (c (G.src e)).2 _ b
    unfold Cost
    unfold weight at le h
    omega

def High (G : Diagram V E X) (x : X) (R : V → E → Prop) (v : V) :=
  ∀ k : Nat, ∃ z, Gain G x R v z ∧ (k : Int) < z

theorem high_iff : ¬ Solved G x R ↔ ∃ v, High G x R v := by
  rw [gains_iff]
  constructor
  · intro no
    obtain ⟨v,b⟩ := Classical.not_forall.mp no
    refine ⟨v,fun k => ?_⟩
    apply Classical.byContradiction
    intro fail
    exact b ⟨k,fun z g => Int.le_of_not_gt (fun l => fail ⟨z,g,l⟩)⟩
  · rintro ⟨v,h⟩ all
    obtain ⟨k,b⟩ := all v
    obtain ⟨z,g,l⟩ := h k
    have := b z g
    omega

theorem High.predecessor (det : Single R) (h : High G x R v) :
    ∃ e, R v e ∧ High G x R (G.src e) := by
  obtain ⟨_,p,l⟩ := h 0
  cases p with
  | stop => omega
  | @step _ e _ a _ =>
    refine ⟨e,a,fun k => ?_⟩
    obtain ⟨_,q,b⟩ := h (k + (weight G x e).toNat)
    cases q with
    | stop => omega
    | @step _ f s c g =>
      obtain rfl := det v f e c a
      exact ⟨s,g,by omega⟩

end TLCA12.Offset.RayTest
