import TLCA12.RayTestSchedule

/-! Solve a family of height inequalities one predecessor region at a
time. Minimize only the value at the target of each local problem. -/
namespace TLCA12.Offset.RayTest
open FomegaCollapse Scheme Network Adapter WalkTest CrossTest PairShape.Probe

variable {X V E : Type} {D : Alphabet X} {G : Diagram V E X}
  {s t : List X} {p : List E} {e : E} {u v : V} {x : X} {i j n : Nat}

def Uses (G : Diagram V E X) (R : V → E → Prop) :=
  ∀ v e, R v e → e ∈ G.slots v

def Single (R : V → E → Prop) :=
  ∀ v e f, R v e → R v f → e = f

inductive Up (G : Diagram V E X) (R : V → E → Prop) (v : V) : V → Prop
  | here : Up G R v v
  | step {u : V} {e : E} : Up G R v u → R u e → Up G R v (G.src e)

variable {R : V → E → Prop}

theorem Up.trans {w : V} (a : Up G R v u) (b : Up G R u w) : Up G R v w := by
  induction b with
  | here => exact a
  | step _ e ih => exact .step ih e

variable [DecidableEq X]

def Solved (G : Diagram V E X) (x : X) (R : V → E → Prop) :=
  ∃ h, ∀ v e, R v e → Cost G x h v e

def Near (G : Diagram V E X) (x : X) (R : V → E → Prop) (v : V) :=
  ∃ h, ∀ u, Up G R v u → ∀ e, R u e → Cost G x h u e

omit [DecidableEq X] in
private theorem least {P : Nat → Prop} (a : ∃ i, P i) :
    ∃ i, P i ∧ ∀ j, P j → i ≤ j := by
  obtain ⟨i,h⟩ := a
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases lower : ∃ j, j < i ∧ P j
    · obtain ⟨j,l,g⟩ := lower
      exact ih j l g
    · exact ⟨i,h,fun j p => Nat.le_of_not_lt fun l => lower ⟨j,l,p⟩⟩

theorem solved_iff : Solved G x R ↔ ∀ v, Near G x R v := by
  constructor
  · rintro ⟨h,b⟩ v
    exact ⟨h,fun u _ => b u⟩
  · intro good
    let ok (v : V) (h : V → Nat) := ∀ u, Up G R v u → ∀ e, R u e → Cost G x h u e
    let P v n := ∃ h, ok v h ∧ h v = n
    have poss (v) : ∃ n, P v n := by
      obtain ⟨h,b⟩ := good v
      exact ⟨_,h,b,rfl⟩
    obtain ⟨m,c⟩ := Classical.axiomOfChoice (fun v => least (poss v))
    refine ⟨m,?_⟩
    intro v e a
    obtain ⟨h,b,eq⟩ := (c v).1
    have sub : ok (G.src e) h := fun u l => b u ((Up.step .here a).trans l)
    have le := (c (G.src e)).2 _ ⟨h,sub,rfl⟩
    have g := b v .here e a
    unfold Cost at *
    omega

end TLCA12.Offset.RayTest
