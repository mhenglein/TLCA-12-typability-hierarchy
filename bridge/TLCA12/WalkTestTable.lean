import TLCA12.WalkTestAction

/-! Literal equality at each port for every requested history,
including histories at ports that never occur in any slot. -/
namespace TLCA12.Offset.WalkTest
open FomegaCollapse Scheme Return

variable {X V E : Type} {D : Alphabet X} {G : Diagram V E X}
  {s t : List X} {p : List E} {e : E} {v : V} {K : List Kind} {r : Nat}

open PairShape.Probe

structure Table (G : Diagram V E X) (ps : List (List E))
    (S : Action D 0 K) (P : List E → Con K .star) : Prop where
  fit : ∀ p, (P p).Fits 0
  base : P [] = dupTy K
  dead : ∀ p ∈ ps, (∀ t, ¬ ends D G p t) → P p = Fan.name K
  link : ∀ p ∈ ps, ∀ e, S.run (G.take e) (P (e :: p)) = S.run (G.give e) (P p)

theorem table [DecidableEq X] (D : Alphabet X) (G : Diagram V E X) (ps : List (List E))
    (ports : Network.FiniteGraph E) :
    ∃ (K : List Kind) (S : Action D 0 K) (P : List E → Con K .star), Table G ps S P := by
  classical
  obtain ⟨es,_,all⟩ := ports
  let xs := [] :: ps ++ ps.flatMap (fun p => es.map (fun e => e :: p))
  have sub {p} (h : p ∈ ps) : p ∈ xs :=
    List.mem_append_left _ (List.mem_cons_of_mem _ h)
  have extra {p} (h : p ∈ ps) (e : E) : e :: p ∈ xs :=
    List.mem_append_right _ (List.mem_flatMap.mpr
      ⟨p,h,List.mem_map.mpr ⟨e,all e,rfl⟩⟩)
  obtain ⟨K,S,F,fit,full,empty,run⟩ := action D G xs
  let P (p : List E) : Con K .star :=
    if h : p ∈ xs then F (start D G h) else Fan.name K
  have lookup (p) (h : p ∈ xs) : P p = F (start D G h) := dite_eq_left h
  refine ⟨K,S,P,?_,?_,?_,?_⟩
  · intro p
    unfold P
    split
    · exact fit _
    · exact Fan.good _ _
  · rw [lookup [] (by simp [xs])]
    exact full _ (fun t => ⟨t,Same.refl _⟩)
  · intro p hp dead
    rw [lookup _ (sub hp)]
    exact empty _ dead
  · intro p hp e
    rw [lookup _ (extra hp e),lookup _ (sub hp),run,run]
    apply congrArg F
    apply Subtype.ext
    funext t
    rw [along,along]
    exact propext derivative

end TLCA12.Offset.WalkTest
