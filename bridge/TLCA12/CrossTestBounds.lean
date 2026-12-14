import TLCA12.CrossTestSupport

/-! Bound the shortest possible final words, separately at each
vertex. Infeasible routes do not contribute to this bound.
The intersection condition includes each path paired with itself. -/
namespace TLCA12.Offset.CrossTest
open FomegaCollapse Scheme Return WalkTest

variable {X V E : Type} {D : Alphabet X} {G : Diagram V E X}
  {s t : List X} {p : List E} {e : E} {v : V} {K : List Kind} {r : Nat}

variable {q h : List E} {w : List (E ⊕ E)} {f : E}

def ShortEnds (D : Alphabet X) (G : Diagram V E X) :=
  ∀ v, ∃ n, ∀ p u, LongPath.Route G u p v → (∃ s t, Path D G.give G.take p s t) →
    ∃ s t, Path D G.give G.take p s t ∧ t.length ≤ n

def Pairs (D : Alphabet X) (G : Diagram V E X) :=
  ∀ p q, Target G p q → JointEnd D G p q

theorem must (h : Common D G) : ShortEnds D G ∧ Pairs D G := by
  constructor
  · intro v
    obtain ⟨t,hv⟩ := h v
    refine ⟨t.length,?_⟩
    intro p u route _
    obtain ⟨s,r⟩ := hv p u route
    exact ⟨s,t,r,Nat.le_refl _⟩
  · rintro p q ⟨u,w,v,l,r⟩
    obtain ⟨t,hv⟩ := h v
    obtain ⟨s,f⟩ := hv p u l
    obtain ⟨z,g⟩ := hv q w r
    exact ⟨t,s,z,f,g⟩

variable [DecidableEq E]

theorem shortEnds_iff : ShortEnds D G ↔
    ∀ v, ∃ n, ∀ p, live G v p → (∃ t, ends D G p t) → ∃ t, ends D G p t ∧ t.length ≤ n := by
  constructor
  · intro h v
    obtain ⟨n,b⟩ := h v
    refine ⟨n,?_⟩
    rintro p l ⟨t,s,g⟩
    obtain ⟨u,route⟩ := active.mp l
    obtain ⟨a,z,ok,le⟩ := b _ u route ⟨s,t,g⟩
    exact ⟨z,⟨a,ok⟩,le⟩
  · intro h v
    obtain ⟨n,b⟩ := h v
    refine ⟨n,?_⟩
    rintro p u r ⟨s,t,g⟩
    have l : live G v p.reverse := active.mpr ⟨u,by simpa using r⟩
    obtain ⟨z,⟨a,ok⟩,le⟩ := b _ l ⟨t,s,by simpa using g⟩
    exact ⟨a,z,by simpa using ok,le⟩

theorem both_iff : Pairs D G ↔
    ∀ v p q, live G v p → live G v q → Roots D G p q := by
  constructor
  · intro h v p q l r
    have tgt : Target G p.reverse q.reverse := target_iff.mpr
      ⟨v,by simpa using l,by simpa using r⟩
    simpa using joint_iff.mp (h _ _ tgt)
  · intro h p q tgt
    obtain ⟨v,l,r⟩ := target_iff.mp tgt
    exact joint_iff.mpr (h v _ _ l r)

end TLCA12.Offset.CrossTest
