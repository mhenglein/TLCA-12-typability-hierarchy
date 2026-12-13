import TLCA12.OffsetCriterion
import TLCA12.OffsetJoin

/-! With empty words on the producing side, the existence of a
simultaneous schedule on a DAG has its own exact path criterion. -/
namespace TLCA12.Offset
open Network Scheme

variable {V E X : Type} {G : Diagram V E X} {D : Alphabet X}
  {v : V} {s : V → List X} {a b : List X}

inductive Trail (G : Diagram V E X) : V → List X → Prop where
  | stop (v : V) : Trail G v []
  | step {e : E} {v : V} {u : List X} : e ∈ G.slots v → Trail G (G.src e) u →
      Trail G v (G.take e ++ u)

def Direct (G : Diagram V E X) := ∀ e, G.give e = []

theorem covers (zero : Direct G) (plan : ∀ v, Aligned D G s v) (h : Trail G v a) :
    ∃ w, Same D (a ++ w) (s v) := by
  induction h with
  | stop => exact ⟨_,.refl _⟩
  | @step e v u he _ ih =>
    obtain ⟨w,z,first,next⟩ := plan v e he
    rw [zero e,List.nil_append] at next
    obtain ⟨x,hx⟩ := ih
    refine ⟨x ++ z,?_⟩
    have eq := ((hx.post z).trans next.symm).pre (G.take e)
    simpa only [List.append_assoc] using eq.trans first.symm

variable [DecidableEq X]

def CompatibleTrails (D : Alphabet X) (G : Diagram V E X) :=
  ∀ v u w, Trail G v u → Trail G v w → Compatible D u w

theorem compatibleOfSchedule (zero : Direct G) (h : Schedulable D G) :
    CompatibleTrails D G := by
  obtain ⟨s,plan⟩ := h
  intro v u w hu hw
  obtain ⟨p,left⟩ := covers zero plan hu
  obtain ⟨q,right⟩ := covers zero plan hw
  exact common.mpr ⟨p,q,left.trans right.symm⟩

private def Seen (D : Alphabet X) (G : Diagram V E X) (v : V) (z : List X) :=
  ∀ i j, D.dep i j → ∃ u, Trail G v u ∧ watch i j z = watch i j u

private theorem choose (zero : Direct G) (all : CompatibleTrails D G)
    (seen : ∀ e ∈ G.slots v, Seen D G (G.src e) (s (G.src e))) :
    ∃ z, Seen D G v z ∧ ∀ e ∈ G.slots v, ∃ w y, Same D z (G.take e ++ w) ∧
      Same D (G.give e ++ w) (s (G.src e) ++ y) := by
  let words := (G.slots v).map (fun e => G.take e ++ s (G.src e))
  have rep (u) (hu : u ∈ words) : Seen D G v u := by
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hu
    intro i j h
    obtain ⟨x,hx,eq⟩ := seen e he i j h
    exact ⟨_,.step he hx,by simpa only [watch,List.filter_append,List.append_cancel_left_eq]
      using eq⟩
  have relate : ∀ x ∈ words, ∀ y ∈ words, Compatible D x y := by
    intro x hx y hy i j dep
    obtain ⟨a,ha,ex⟩ := rep x hx _ _ dep
    obtain ⟨b,hb,ey⟩ := rep y hy _ _ dep
    rw [ex,ey]
    exact all v _ _ ha hb i j dep
  obtain ⟨z,top,member⟩ := leastList relate
  refine ⟨z,?_,?_⟩
  · intro i j d
    rcases member i j d with h | ⟨x,hx,h⟩
    · exact ⟨[],.stop v,h⟩
    · obtain ⟨a,ha,e⟩ := rep x hx i j d
      exact ⟨a,ha,h.trans e⟩
  · intro e he
    obtain ⟨w,hw⟩ := top _ (List.mem_map_of_mem he)
    rw [List.append_assoc] at hw
    exact ⟨_,w,hw.symm,by rw [zero e,List.nil_append]; exact .refl _⟩

theorem schedule_iff (fin : FiniteGraph V) (acyclic : Acyclic G.d) (zero : Direct G) :
    Schedulable D G ↔ CompatibleTrails D G := by
  refine ⟨compatibleOfSchedule zero,fun h => ?_⟩
  apply bySteps fin acyclic (Inv := Seen D G)
  exact fun _ _ prior => choose zero h prior

theorem trailEquivalence (fin : FiniteGraph V) (acyclic : Acyclic G.d) (zero : Direct G)
    (h : CompatibleTrails D G) (r : Nat) (p : V → Option FomegaCollapse.Tm) :
    At D r G p ↔ AtOrder r G.d p := iff_order ((schedule_iff fin acyclic zero).mpr h)

end TLCA12.Offset
