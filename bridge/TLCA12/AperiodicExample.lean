import TLCA12.AperiodicSmart

/-! The concrete graph has twelve vertices, each with three
incoming slots. The same open term labels all twelve vertices. -/
namespace TLCA12.Offset.Aperiodic.Smart
open Sym Scheme Return LongPath Fold

def syms := [z,o,t]
def vertices := pairs [true,false] (pairs [true,false] syms)
def ports := pairs vertices syms
def G := smart.graph ports

theorem all : ∀ e, e ∈ ports := by
  have a : ∀ s, s ∈ syms := by intro s; cases s <;> simp [syms]
  have d : ∀ b, b ∈ [true,false] := by intro b; cases b <;> simp
  exact pairs_all (pairs_all d (pairs_all d a)) a

theorem counts : vertices.length = 12 ∧ vertices.Nodup ∧ ports.length = 36 ∧ ports.Nodup := by
  decide

theorem arity (v : Vertex) : (G.d v).length = 3 := by
  obtain ⟨d,m,s⟩ := v
  cases d <;> cases m <;> cases s <;> decide

theorem long : Long (stacks Sym) G :=
  smart.long ports all ((true,true,z),fun _ _ => z)

theorem hierarchy (j : Nat) :
    (node j 3).Normal ∧ Threshold (stacks Sym) G j (fun _ => node j 3) := by
  have eq : labels G.d j = fun _ => node j 3 := by
    funext v; unfold labels; rw [arity]
  exact ⟨normal _ _, eq ▸ (smart.orders ports all (true,true,z) z j).2⟩

theorem no_tour :
    ¬ ∃ w : Tour G, Twice (stacks Sym) G.give G.take w.ports :=
  fun h => no_period ((smart.tour_iff ports all).mp h)

/-- A single finite network simultaneously refutes necessity of a
repeatable tour at every positive threshold. -/
theorem separation :
    Long (stacks Sym) G ∧
    (¬ ∃ w : Tour G, Twice (stacks Sym) G.give G.take w.ports) ∧
    ∀ j, (node j 3).Normal ∧ Threshold (stacks Sym) G j (fun _ => node j 3) :=
  ⟨long,no_tour,hierarchy⟩

end TLCA12.Offset.Aperiodic.Smart
