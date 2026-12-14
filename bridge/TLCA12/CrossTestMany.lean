import TLCA12.CrossTestHeight

/-! Testing any finite number of incoming
walks together gives exactly the same information as testing pairs. -/
namespace TLCA12.Offset.CrossTest
open FomegaCollapse Scheme Return WalkTest

variable {X V E : Type} {D : Alphabet X} {G : Diagram V E X}
  {s t : List X} {p : List E} {e : E} {v : V} {K : List Kind} {r : Nat}

variable {q h : List E} {w : List (E ⊕ E)} {f : E}

open PairShape.Probe Adapter

def Families (D : Alphabet X) (G : Diagram V E X) :=
  ∀ v (ps : List (List E)), (∀ p ∈ ps, ∃ u, LongPath.Route G u p v) →
    ∃ t, ∀ p ∈ ps, ∃ s, Path D G.give G.take p s t

theorem families_iff : Families D G ↔ Pairs D G := by
  classical
  constructor
  · rintro h p q ⟨u,w,v,l,r⟩
    have every : ∀ z ∈ [p,q], ∃ a, LongPath.Route G a z v := by
      intro z hz
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
      rcases hz with rfl|rfl
      · exact ⟨_,l⟩
      · exact ⟨_,r⟩
    obtain ⟨t,f⟩ := h _ _ every
    obtain ⟨a,s⟩ := f p (by simp)
    obtain ⟨b,d⟩ := f q (by simp)
    exact ⟨t,a,b,s,d⟩
  intro h v ps all
  have choose (p) : ∃ a, p ∈ ps → ends D G p.reverse = Divides D a := by
    by_cases m : p ∈ ps
    · obtain ⟨u,l⟩ := all _ m
      obtain ⟨t,s,_,run,_⟩ := h p p ⟨u,u,v,l,l⟩
      have end' : ends D G p.reverse t := ⟨s,by simpa using run⟩
      obtain ⟨a,eq⟩ := WalkTest.principal ⟨t,end'⟩
      exact ⟨a,fun _ => eq⟩
    · exact ⟨[],fun p => False.elim (m p)⟩
  obtain ⟨g,form⟩ := Classical.axiomOfChoice choose
  have compat : ∀ a ∈ ps.map g, ∀ b ∈ ps.map g, Compatible D a b := by
    intro a ha b hb
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp ha
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hb
    obtain ⟨u,l⟩ := all _ hp
    obtain ⟨w,r⟩ := all _ hq
    obtain ⟨t,f,z⟩ := joint_iff.mp (h _ _ ⟨u,w,v,l,r⟩)
    rw [form _ hp] at f
    rw [form _ hq] at z
    obtain ⟨s,x⟩ := f
    obtain ⟨o,y⟩ := z
    exact Return.overlap (x.symm.trans y)
  obtain ⟨t,hit,_⟩ := leastList compat
  refine ⟨t,?_⟩
  intro p hp
  obtain ⟨z,f⟩ := hit (g p) (List.mem_map.mpr ⟨p,hp,rfl⟩)
  have end' : ends D G p.reverse t := by
    rw [form p hp]
    exact ⟨z,f.symm⟩
  simpa only [ends,List.reverse_reverse] using end'

end TLCA12.Offset.CrossTest
