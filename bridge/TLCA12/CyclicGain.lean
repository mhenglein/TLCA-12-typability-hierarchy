import TLCA12.CyclicLength

/-!
The growth certificate already forces a directed cycle.  This is the
graph-theoretic part of the cyclic converse.  The typing counterexample is
separate because it must turn the numerical gain into local declarations.
-/
namespace TLCA12.Offset.Cyclic

open TLCA12.Offset Network

variable {V E X : Type}

private theorem noPPlan {d : V → List V} {P : V → Prop}
    {past todo : List V} (plan : Plan d past todo)
    (pastP : ∀ u, u ∈ past → ¬ P u)
    (todoP : ∃ v, v ∈ todo ∧ P v)
    (step : ∀ v, P v → ∃ u, u ∈ d v ∧ P u) : False := by
  induction todo generalizing past with
  | nil =>
      simp at todoP
  | cons v todo ih =>
      rcases plan with ⟨_, inputs, rest⟩
      by_cases hv : P v
      · obtain ⟨u, hu, hPu⟩ := step v hv
        have huPast : u ∈ past := inputs u hu
        exact pastP u huPast hPu
      · apply ih (past := v :: past)
        · exact rest
        · intro u hu
          rcases List.mem_cons.mp hu with rfl | h
          · exact hv
          · exact pastP u h
        · rcases todoP with ⟨u, hu, hPu⟩
          exact ⟨u, (List.mem_cons.mp hu).resolve_left (fun e => hv (e ▸ hPu)), hPu⟩

/-! A nonempty finite predecessor-closed set cannot occur in an acyclic
graph.  The proof uses the repository's topological-plan construction and
does not choose a vertex enumeration in the theorem statement. -/
theorem growing_not_acyclic {G : Diagram V E X} {a b : E → Nat}
    (fin : FiniteGraph V) (grow : Growing G a b) : ¬ Acyclic G.d := by
  intro ac
  obtain ⟨todo, plan, cover⟩ := Network.schedule fin ac
  obtain ⟨_, _, P, ⟨v, hv⟩, close⟩ := grow
  apply noPPlan plan (pastP := by simp)
    (todoP := ⟨v, cover v, hv⟩)
    (step := by
      intro u hPu
      obtain ⟨e, he, hPe, _⟩ := close u hPu
      exact ⟨G.src e, List.mem_map_of_mem he, hPe⟩)

end TLCA12.Offset.Cyclic
