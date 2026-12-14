import TLCA12.CrossTestBounds

/-! Pairwise common endpoints suffice on any set of histories with
bounded shortest endings and finite receiving range. Use the existing
finite family join theorem only on generators that actually occur. -/
namespace TLCA12.Offset.CrossTest
open FomegaCollapse Scheme Return WalkTest

variable {X V E : Type} {D : Alphabet X} {G : Diagram V E X}
  {s t : List X} {p : List E} {e : E} {v : V} {K : List Kind} {r : Nat}

variable {q h : List E} {w : List (E ⊕ E)} {f : E}

open Adapter PairShape.Probe

private def words (xs : List X) : Nat → List (List X)
  | 0 => [[]]
  | n+1 => [] :: xs.flatMap (fun x => (words xs n).map (List.cons x))

private theorem listed {xs w : List X} {n : Nat} (sub : ∀ x ∈ w, x ∈ xs)
    (le : w.length ≤ n) : w ∈ words xs n := by
  induction n generalizing w with
  | zero =>
    obtain rfl := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero le)
    exact List.mem_cons_self
  | succ n ih =>
    cases w with
    | nil => exact List.mem_cons_self
    | cons x w =>
      apply List.mem_cons_of_mem
      exact List.mem_flatMap.mpr ⟨x,sub _ List.mem_cons_self,List.mem_map.mpr
        ⟨w,ih (fun a m => sub a (List.mem_cons_of_mem _ m)) (Nat.le_of_succ_le_succ le),rfl⟩⟩

private theorem commonAt [DecidableEq E] [DecidableEq X]
    (fin : FiniteInputs G) (bound : ShortEnds D G) (pair : Pairs D G) (v : V) :
    ∃ t, Arrives D G v t := by
  classical
  obtain ⟨ws,all⟩ := fin
  obtain ⟨n,len⟩ := shortEnds_iff.mp bound v
  have sub : ∀ e, ∀ x ∈ G.take e, x ∈ ws.flatten :=
    fun e x hx => List.mem_flatten.mpr ⟨_,all e,hx⟩
  let good (a : List X) := ∃ p, live G v p ∧ ends D G p = Divides D a
  let as := (words ws.flatten n).filter (fun a => decide (good a))
  have read (a) (ha : a ∈ as) : good a :=
    of_decide_eq_true (List.mem_filter.mp ha).2
  have paired := both_iff.mp pair v
  have compat : ∀ a ∈ as, ∀ b ∈ as, Compatible D a b := by
    intro a ha b hb
    obtain ⟨p,lp,hp⟩ := read a ha
    obtain ⟨q,lq,hq⟩ := read b hb
    obtain ⟨t,g,h⟩ := paired _ _ lp lq
    rw [hp] at g
    rw [hq] at h
    obtain ⟨u,l⟩ := g
    obtain ⟨w,r⟩ := h
    exact Return.overlap (l.symm.trans r)
  obtain ⟨t,hits,_⟩ := leastList compat
  refine ⟨t,arrives_iff.mpr ?_⟩
  intro p lp
  obtain ⟨u,h,_⟩ := paired p p lp lp
  obtain ⟨m,run,le⟩ := len _ lp ⟨u,h⟩
  obtain ⟨a,eq,sup,l⟩ := support sub run
  have mem : a ∈ as := List.mem_filter.mpr ⟨listed sup (Nat.le_trans l le),
    decide_eq_true (show good a from ⟨p,lp,eq⟩)⟩
  obtain ⟨s,step⟩ := hits _ mem
  rw [eq]
  exact ⟨s,step.symm⟩

theorem schedule (fin : FiniteInputs G) :
    Schedulable D G ↔ ShortEnds D G ∧ Pairs D G := by
  classical
  rw [WalkTest.schedule_iff]
  exact ⟨must,fun h => commonAt fin h.1 h.2⟩

end TLCA12.Offset.CrossTest
