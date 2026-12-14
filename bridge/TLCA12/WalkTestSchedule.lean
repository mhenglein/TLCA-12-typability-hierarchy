import TLCA12.WalkTestMeet

/-! A common possible final word at each vertex characterizes
schedules. No bound on the network or word range is required. -/
namespace TLCA12.Offset.WalkTest
open FomegaCollapse Scheme Return

variable {X V E : Type} {D : Alphabet X} {G : Diagram V E X}
  {s t : List X} {p : List E} {e : E} {v : V} {K : List Kind} {r : Nat}


open Adapter

def Arrives (D : Alphabet X) (G : Diagram V E X) (v : V) (t : List X) :=
  ∀ p u, LongPath.Route G u p v → ∃ s, Path D G.give G.take p s t

def Common (D : Alphabet X) (G : Diagram V E X) :=
  ∀ v, ∃ t, Arrives D G v t

theorem arrives_iff [DecidableEq E] : Arrives D G v t ↔
    ∀ p, live G v p → ends D G p t := by
  constructor
  · intro h p l
    obtain ⟨u,path⟩ := active.mp l
    exact h _ _ path
  · intro h p u path
    have l : live G v p.reverse := active.mpr ⟨u,by simpa using path⟩
    simpa only [ends,List.reverse_reverse] using h _ l

variable [DecidableEq X]

theorem least {t : List X} (h : Arrives D G v t) :
    ∃ w, Arrives D G v w ∧ ∀ z, Arrives D G v z → Divides D w z := by
  classical
  obtain ⟨w,low,high⟩ := greatest (D := D) h
  refine ⟨w,arrives_iff.mpr ?_,low⟩
  intro p hp
  obtain ⟨a,eq⟩ := principal ⟨_,arrives_iff.mp h p hp⟩
  rw [eq]
  exact high a (fun z hz => eq ▸ arrives_iff.mp hz p hp)

theorem reached {s : V → List X} (h : ∀ v, Aligned D G s v) (v : V) :
    Arrives D G v (s v) := by
  classical
  apply arrives_iff.mpr
  intro p
  induction p generalizing v with
  | nil => exact fun _ => ⟨_,Same.refl _⟩
  | cons e p ih =>
    simp only [live,Bool.and_eq_true,decide_eq_true_eq]
    rintro ⟨he,hp⟩
    obtain ⟨w,z,hv,hs⟩ := h v e he
    exact changeEnd (derivative.mpr (extendEnd (ih (G.src e) hp) ⟨z,hs⟩)) hv.symm

theorem leastSchedule (h : Common D G) :
    ∃ s, (∀ v, Aligned D G s v) ∧ ∀ v t, Arrives D G v t ↔ Divides D (s v) t := by
  classical
  obtain ⟨s,good⟩ := Classical.axiomOfChoice (fun v => least (h v).choose_spec)
  refine ⟨s,?_,?_⟩
  · intro v e he
    have ext (p : List E) (hp : live G (G.src e) p) : ends D G (e::p) (s v) :=
      arrives_iff.mp (good v).1 _ (by simp [live,he,hp])
    obtain ⟨_,_,w,_,hv⟩ := WalkTest.extend.mp (ext [] rfl)
    have atSrc : Arrives D G (G.src e) (G.give e ++ w) :=
      arrives_iff.mpr (fun p hp => derivative.mp (changeEnd (ext p hp) hv))
    obtain ⟨z,hz⟩ := (good _).2 _ atSrc
    exact ⟨w,z,hv,hz⟩
  · intro v t
    exact ⟨(good v).2 t,fun le => arrives_iff.mpr
      (fun p hp => extendEnd (arrives_iff.mp (good v).1 p hp) le)⟩

theorem schedule_iff : Schedulable D G ↔ Common D G := by
  constructor
  · rintro ⟨s,h⟩ v
    exact ⟨s v,reached h v⟩
  · intro h
    obtain ⟨s,ok,_⟩ := leastSchedule h
    exact ⟨s,ok⟩

end TLCA12.Offset.WalkTest
