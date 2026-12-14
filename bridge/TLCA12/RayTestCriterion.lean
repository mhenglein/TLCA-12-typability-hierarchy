import TLCA12.RayTestFork
import TLCA12.RayTestOrdinary

/-! With finitely many upstream branching vertices at each target,
two finite histories or one selected port at a time detect every failure. -/
namespace TLCA12.Offset.RayTest
open FomegaCollapse Scheme Network Adapter WalkTest CrossTest PairShape.Probe

variable {X V E : Type} {D : Alphabet X} {G : Diagram V E X}
  {s t : List X} {p : List E} {e : E} {u v : V} {x : X} {i j n : Nat}

theorem policies [DecidableEq X] (fin : FiniteInputs G) (no : ¬ Cyclic.Counter D G)
    (x : X) : Policies G x := by
  intro R h det
  obtain ⟨ws,m⟩ := fin
  obtain ⟨n,b⟩ := Cyclic.ceiling List.length ws
  have cap (e) : (G.take e).count x ≤ n := Nat.le_trans List.count_le_length (b _ (m e))
  exact Classical.byContradiction fun bad => no (RayTest.counter D cap h det bad)

theorem separation (fin : FiniteInputs G) (few : Few G) :
    Cyclic.Counter D G ↔ ¬ Schedulable D G := by
  classical
  constructor
  · rintro ⟨_,_,lit,no⟩ h
    exact no ((Offset.iff_order h).mp (lit 0).test).omega
  · intro fail
    apply Classical.byContradiction
    intro no
    apply fail
    apply (RayTest.schedule_iff fin).mpr
    exact ⟨Classical.byContradiction fun bad => no (CrossTest.counter fin bad),
      fun x => (policies_iff few).mp (policies fin no x)⟩

theorem criterion (fin : FiniteInputs G) (few : Few G) (r : Nat)
    (R : (V → Option Tm) → Prop)
    (lo : ∀ p, Dual.Literal D r G p → R p) (hi : ∀ p, R p → At D r G p) :
    (∀ p, R p ↔ AtOrder r G.d p) ↔ Schedulable D G := by
  constructor
  · intro eq
    apply Classical.byContradiction
    intro bad
    obtain ⟨_,_,lit,no⟩ := (separation fin few).mpr bad
    exact no ((eq _).mp (lo _ (lit r))).omega
  · intro ok p
    exact ⟨fun g => (Offset.iff_order ok).mp (hi _ g),fun g => lo _ (.ordinary D g)⟩

theorem normalTest (fin : FiniteInputs G) (few : Few G) (r : Nat) :
    (∀ m : V → Tm, (∀ v, (m v).Normal) →
      Dual.Literal D r G (fun v => some (m v)) → Unbounded G.d (fun v => some (m v))) ↔
    Schedulable D G := by
  constructor
  · intro all
    apply Classical.byContradiction
    intro bad
    obtain ⟨m,n,lit,no⟩ := (separation fin few).mpr bad
    exact no (all m n (lit r))
  · exact fun ok _ _ h => ((Offset.iff_order ok).mp h.test).omega

end TLCA12.Offset.RayTest
