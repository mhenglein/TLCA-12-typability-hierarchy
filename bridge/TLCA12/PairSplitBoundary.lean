import TLCA12.PairSplitDelay

/-! The exact condition is that the unmarked part admits vertex heights.
One normal counterexample works at all orders if it fails. -/
namespace TLCA12.Offset.PairSplit
open FomegaCollapse Scheme PairShape Network

variable {K : List Kind} {r : Nat} {s t : KSub K K}
  {X V E : Type} {G : Diagram V E X} {p : V → Option Tm}
  {A : V → Con K .star} {B : E → Con K .star}
  {P Q : Con K .star} {S : V → Prop} {v : V} {e : E} {i j n : Nat}

theorem small (fail : ¬ After G S) :
    ∃ m : V → Tm, (∀ v, (m v).Normal ∧ (m v).nodes = 2) ∧
      (∀ r, Marked G (fun v => some (m v)) r S) ∧ ¬ Unbounded G.d (fun v => some (m v)) := by
  classical
  obtain ⟨U,route⟩ := endless_iff.mp fail
  have choose (v) : ∃ x : Tm,
      (U v → ∃ e i, (G.slots v)[i]? = some e ∧ U (G.src e) ∧ x = .lam (.var (i+1))) ∧
      (¬ U v → x = Network.identity) := by
    by_cases live : U v
    · obtain ⟨u,mem,g⟩ := (route.2 v live).2
      obtain ⟨e,he,rfl⟩ := List.mem_map.mp mem
      obtain ⟨i,slot⟩ := List.mem_iff_getElem?.mp he
      exact ⟨_,fun _ => ⟨e,i,slot,g,rfl⟩,fun h => False.elim (h live)⟩
    · exact ⟨_,fun h => False.elim (live h),fun _ => rfl⟩
  obtain ⟨m,hm⟩ := Classical.axiomOfChoice choose
  refine ⟨m,?_,solution route hm,?_⟩
  · intro v
    by_cases live : U v
    · obtain ⟨_,_,_,_,eq⟩ := (hm v).1 live
      rw [eq]
      exact ⟨trivial,rfl⟩
    · rw [(hm v).2 live]
      exact ⟨trivial,rfl⟩
  · rintro ⟨K,A,g⟩
    have no (n : Nat) (v : V) (h : U v) (eq : Spine.value (A v) = n) : False := by
      induction n using Nat.strongRecOn generalizing v with
      | ind n ih =>
        obtain ⟨e,i,slot,live,term⟩ := (hm v).1 h
        obtain ⟨_,typed⟩ := (g v (m v) rfl).finite_order
        rw [term] at typed
        have less := MinBound.balance typed (A := A (G.src e)) (i := i)
          (by simp [Diagram.d,slot]) (.lam .here)
        exact ih _ (show Spine.value (A (G.src e)) < n by omega) _ live rfl
    obtain ⟨v,h⟩ := route.1
    exact no _ v h rfl

theorem boundary (G : Diagram V E X) (S : V → Prop) (r : Nat) :
    (∀ p, Marked G p r S ↔ AtOrder r G.d p) ↔ After G S := by
  refine ⟨?_,fun h _ => PairSplit.ordinary_iff h⟩
  intro all
  apply Classical.byContradiction
  intro fail
  obtain ⟨m,_,yes,no⟩ := small fail
  exact no ((all _).mp (yes r)).omega

end TLCA12.Offset.PairSplit
