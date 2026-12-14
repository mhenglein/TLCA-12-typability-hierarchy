import TLCA12.RayTestMerge

/-! When a vertex has several ports from just one supplier, retain a
port maximizing receiving count minus sending count. -/
namespace TLCA12.Offset.RayTest
open FomegaCollapse Scheme Network Adapter WalkTest CrossTest PairShape.Probe

variable {X V E : Type} {D : Alphabet X} {G : Diagram V E X}
  {s t : List X} {p : List E} {e : E} {u v : V} {x : X} {i j n : Nat}

def Fork (G : Diagram V E X) (R : V → E → Prop) (v : V) :=
  ∃ e f, R v e ∧ R v f ∧ G.src e ≠ G.src f

variable {R : V → E → Prop}

private theorem best (w : E → Int) (xs : List E) (hne : xs ≠ []) :
    ∃ e ∈ xs, ∀ f ∈ xs, w f ≤ w e := by
  induction xs with
  | nil => contradiction
  | cons e xs ih =>
    by_cases emp : xs = []
    · subst xs
      exact ⟨e,List.mem_cons_self,by simp⟩
    obtain ⟨f,m,h⟩ := ih emp
    rcases Int.le_total (w e) (w f) with a|b
    · exact ⟨f,List.mem_cons_of_mem e m,List.forall_mem_cons.mpr ⟨a,h⟩⟩
    · exact ⟨e,List.mem_cons_self,List.forall_mem_cons.mpr
        ⟨Int.le_refl _,fun i hi => Int.le_trans (h i hi) b⟩⟩

variable [DecidableEq X]

def Policies (G : Diagram V E X) (x : X) :=
  ∀ Q, Uses G Q → Single Q → Solved G x Q

theorem noFork (used : Uses G R) (no : ∀ v, ¬ Fork G R v)
    (all : Policies G x) : Solved G x R := by
  classical
  let w (e) := ((G.take e).count x : Int) - (G.give e).count x
  have pick (v) : ∃ q : E → Prop, (∀ e, q e → R v e) ∧
      (∀ e f, q e → q f → e = f) ∧
      ∀ e, R v e → ∃ f, q f ∧ w e ≤ w f := by
    let xs := (G.slots v).filter (fun e => decide (R v e))
    have mem (e) (r : R v e) : e ∈ xs :=
      List.mem_filter.mpr ⟨used v e r,decide_eq_true r⟩
    by_cases z : xs = []
    · exact ⟨fun _ => False,by simp,by simp,fun e h => False.elim (by
        have a := mem e h
        rw [z] at a
        contradiction)⟩
    obtain ⟨f,m,h⟩ := best w xs z
    have r : R v f := of_decide_eq_true (List.mem_filter.mp m).2
    exact ⟨fun e => e = f,fun _ eq => eq.symm ▸ r,fun _ _ a b => a.trans b.symm,
      fun e a => ⟨f,rfl,h e (mem e a)⟩⟩
  obtain ⟨q,c⟩ := Classical.axiomOfChoice pick
  obtain ⟨h,b⟩ := all q (fun v e a => used v e ((c v).1 e a)) (fun v => (c v).2.1)
  refine ⟨h,?_⟩
  intro v e r
  obtain ⟨f,m,l⟩ := (c v).2.2 e r
  have eq : G.src e = G.src f := Classical.byContradiction fun ne =>
    no v ⟨e,f,r,(c v).1 f m,ne⟩
  have a := b v f m
  unfold Cost at *
  rw [eq]
  unfold w at l
  omega

end TLCA12.Offset.RayTest
