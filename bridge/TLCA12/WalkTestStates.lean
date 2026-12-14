import TLCA12.WalkTestLast

/-! Merge every equal quotient, including equalities between
different histories. The finite state set does not enumerate letters. -/
namespace TLCA12.Offset.WalkTest
open FomegaCollapse Scheme Return

variable {X V E : Type} {D : Alphabet X} {G : Diagram V E X}
  {s t : List X} {p : List E} {e : E} {v : V} {K : List Kind} {r : Nat}

open PairShape.Probe

def reach (D : Alphabet X) (G : Diagram V E X) (p : List E) (u t : List X) :=
  ends D G p (u ++ t)

def Q (D : Alphabet X) (G : Diagram V E X) (ps : List (List E)) :=
  {L : List X → Prop // ∃ p ∈ ps, ∃ u, L = reach D G p u}

variable {ps : List (List E)}

def start (D : Alphabet X) (G : Diagram V E X) (h : p ∈ ps) : Q D G ps :=
  ⟨ends D G p,p,h,[],rfl⟩

private theorem listOne [DecidableEq X] (D : Alphabet X) (G : Diagram V E X) (p : List E) :
    ∃ ls : List (List X → Prop), ∀ u, reach D G p u ∈ ls := by
  by_cases h : ∃ t, ends D G p t
  · obtain ⟨w,e⟩ := principal h
    refine ⟨states D w,fun u => ?_⟩
    rw [show reach D G p u = language D w u by funext t; unfold reach; rw [e]; rfl]
    exact PairShape.Probe.finite D w u
  · refine ⟨[fun _ => False], fun u => ?_⟩
    apply List.mem_singleton.mpr
    funext t
    exact propext ⟨fun g => h ⟨_,g⟩,False.elim⟩

theorem enumerate [DecidableEq X] (D : Alphabet X) (G : Diagram V E X) (ps : List (List E)) :
    ∃ qs : List (Q D G ps), ∀ q, q ∈ qs := by
  classical
  obtain ⟨f,h⟩ := Classical.axiomOfChoice (listOne D G)
  let P (L : List X → Prop) := ∃ p ∈ ps, ∃ u, L = reach D G p u
  let ls := (ps.flatMap f).filter (fun L => decide (P L))
  have good {L} (mem : L ∈ ls) : P L := of_decide_eq_true (List.mem_filter.mp mem).2
  refine ⟨ls.attach.map (fun t => ⟨t.val,good t.property⟩),?_⟩
  rintro ⟨L,p,hp,u,rfl⟩
  have mem : reach D G p u ∈ ls := List.mem_filter.mpr
    ⟨List.mem_flatMap.mpr ⟨p,hp,h p u⟩,decide_eq_true (show P _ from ⟨p,hp,u,rfl⟩)⟩
  exact List.mem_map.mpr ⟨⟨_,mem⟩,List.mem_attach _ _,rfl⟩

def move (q : Q D G ps) (a : X) : Q D G ps :=
  ⟨fun t => q.val (a :: t),by
    obtain ⟨p,hp,u,eq⟩ := q.property
    refine ⟨p,hp,u ++ [a],?_⟩
    funext t
    simp only [eq,reach,List.append_assoc,List.singleton_append]⟩

theorem swap (q : Q D G ps) (a b : X) (h : ¬ D.dep a b) :
    move (move q a) b = move (move q b) a := by
  obtain ⟨p,_,u,eq⟩ := q.property
  apply Subtype.ext
  funext t
  change q.val (a::b::t) = q.val (b::a::t)
  rw [eq]
  have same := (Same.swap (u := t) h).pre u
  exact propext ⟨fun g => changeEnd g same,fun g => changeEnd g same.symm⟩

theorem along (q : Q D G ps) (s t : List X) :
    (s.foldl move q).val t = q.val (s ++ t) := by
  induction s generalizing q with
  | nil => rfl
  | cons a s ih => exact ih (move q a)

end TLCA12.Offset.WalkTest
