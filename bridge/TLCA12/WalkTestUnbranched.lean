import TLCA12.WalkTestSchedule
import TLCA12.WalkTestLimit

/-! With bounded incoming lengths and a single port name per list,
one longest history at a vertex accounts for all shorter ones. -/
namespace TLCA12.Offset.WalkTest
open FomegaCollapse Scheme Return

variable {X V E : Type} {D : Alphabet X} {G : Diagram V E X}
  {s t : List X} {p : List E} {e : E} {v : V} {K : List Kind} {r : Nat}


open Adapter PairShape

def Full (D : Alphabet X) (G : Diagram V E X) :=
  ∀ p u v, LongPath.Route G u p v → ∃ s t, Path D G.give G.take p s t

def Single (G : Diagram V E X) :=
  ∀ v e f, e ∈ G.slots v → f ∈ G.slots v → e = f

theorem full_iff [DecidableEq E] :
    Full D G ↔ ∀ v p, live G v p → ∃ t, ends D G p t := by
  constructor
  · intro h v p l
    obtain ⟨u,r⟩ := active.mp l
    obtain ⟨s,t,run⟩ := h _ _ _ r
    exact ⟨t,s,run⟩
  · intro h p u v path
    have l : live G v p.reverse := active.mpr ⟨u,by simpa using path⟩
    obtain ⟨t,s,run⟩ := h _ _ l
    exact ⟨s,t,by simpa using run⟩

theorem longest [DecidableEq E] (height : Heights G.d) (single : Single G)
    (D : Alphabet X) (v : V) :
    ∃ p, live G v p ∧ ∀ t, ends D G p t → Arrives D G v t := by
  classical
  obtain ⟨k,less⟩ := height
  suffices aux : ∀ n v, k v < n →
      ∃ p, live G v p ∧ ∀ t, ends D G p t → Arrives D G v t from
    aux _ v (Nat.lt_succ_self _)
  intro n
  induction n with
  | zero => exact fun _ lt => False.elim (Nat.not_lt_zero _ lt)
  | succ n ih =>
    intro v lt
    by_cases has : ∃ e, e ∈ G.slots v
    · obtain ⟨e,he⟩ := has
      have step := less v (G.src e) (List.mem_map.mpr ⟨e,he,rfl⟩)
      obtain ⟨p,l,h⟩ := ih (G.src e) (by omega)
      refine ⟨e::p,by simp [live,he,l],?_⟩
      intro t end'
      apply arrives_iff.mpr
      rintro (_|⟨f,q⟩) use
      · exact ⟨_,Same.refl _⟩
      simp only [live,Bool.and_eq_true,decide_eq_true_eq] at use
      obtain rfl := single v e f he use.1
      obtain ⟨m,prev,last⟩ := WalkTest.extend.mp end'
      exact WalkTest.extend.mpr ⟨m,arrives_iff.mp (h m prev) q use.2,last⟩
    · refine ⟨[],rfl,?_⟩
      intro t _
      apply arrives_iff.mpr
      rintro (_|⟨e,p⟩) use
      · exact ⟨_,Same.refl _⟩
      simp only [live,Bool.and_eq_true,decide_eq_true_eq] at use
      exact False.elim (has ⟨e,use.1⟩)

theorem common_iff (height : Heights G.d) (single : Single G) :
    Common D G ↔ Full D G := by
  classical
  constructor
  · intro h p u v path
    obtain ⟨t,h⟩ := h v
    obtain ⟨s,r⟩ := h p u path
    exact ⟨s,t,r⟩
  · intro h v
    obtain ⟨p,l,g⟩ := longest height single D v
    obtain ⟨t,run⟩ := full_iff.mp h v p l
    exact ⟨t,g t run⟩

end TLCA12.Offset.WalkTest
