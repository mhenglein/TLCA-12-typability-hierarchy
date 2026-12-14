import TLCA12.RayTestMax

/-! A separate finite list of branching ancestors at each target is
sufficient. Neither a global list nor a bound on path length is required. -/
namespace TLCA12.Offset.RayTest
open FomegaCollapse Scheme Network Adapter WalkTest CrossTest PairShape.Probe

variable {X V E : Type} {D : Alphabet X} {G : Diagram V E X}
  {s t : List X} {p : List E} {e : E} {u v : V} {x : X} {i j n : Nat}

def Inputs (G : Diagram V E X) (v : V) (e : E) := e ∈ G.slots v

def Few (G : Diagram V E X) :=
  ∀ v, ∃ ws : List V, ∀ u, Up G (Inputs G) v u → Fork G (Inputs G) u → u ∈ ws

variable [DecidableEq X] {R : V → E → Prop}

theorem finiteForks (all : Policies G x) (ws : List V) (used : Uses G R)
    (cover : ∀ v, Fork G R v → v ∈ ws) : Solved G x R := by
  induction ws generalizing R with
  | nil => exact noFork used (fun v a => List.not_mem_nil (cover v a)) all
  | cons w ws ih =>
    have solve (xs : List E) (single : ∀ e ∈ xs, ∀ f ∈ xs, e = f) :
        Solved G x (Only R w xs) := by
      apply ih (fun v e h => used v e h.1)
      rintro v ⟨e,f,a,b,ne⟩
      apply (List.mem_cons.mp (cover v ⟨e,f,a.1,b.1,ne⟩)).resolve_left
      intro eq
      exact ne (congrArg G.src (single e (a.2 eq) f (b.2 eq)))
    obtain ⟨h,c⟩ := combine w (G.slots w) (solve [] (by simp))
      (fun e => solve [e] (by simp))
    exact ⟨h,fun v e m => c v e ⟨m,fun eq => eq ▸ used v e m⟩⟩

theorem policies_iff (few : Few G) : Policies G x ↔ HeightsAt G x := by
  constructor
  · intro all
    apply (solved_iff (R := Inputs G)).mpr
    intro v
    obtain ⟨ws,finite⟩ := few v
    let R u e := Up G (Inputs G) v u ∧ Inputs G u e
    have used : Uses G R := fun _ _ h => h.2
    have cover (u) : Fork G R u → u ∈ ws := by
      rintro ⟨e,f,a,b,ne⟩
      exact finite u a.1 ⟨e,f,a.2,b.2,ne⟩
    obtain ⟨h,b⟩ := finiteForks all ws used cover
    exact ⟨h,fun u a e m => b u e ⟨a,m⟩⟩
  · rintro ⟨h,b⟩ R used _
    exact ⟨h,fun v e m => b v e (used v e m)⟩

end TLCA12.Offset.RayTest
