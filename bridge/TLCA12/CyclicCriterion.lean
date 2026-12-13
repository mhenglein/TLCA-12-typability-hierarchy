import TLCA12.CyclicTables
import TLCA12.CyclicMax
import TLCA12.CyclicGrowth

/-! Universal equivalence to ordinary sharing, at a fixed constructor
order. No acyclicity or commutation hypotheses on the two families of
words are required. A failure is witnessed by one total normal program. -/
namespace TLCA12.Offset.Cyclic
open FomegaCollapse Network Scheme Dual

variable {V E X : Type} [DecidableEq X] {G : Diagram V E X}
  {D : Alphabet X} {r : Nat}

theorem counter (fin : FiniteGraph V) (ports : FiniteGraph E)
    (fail : ¬ Complete D G) : Counter D G := by
  classical
  apply Classical.byContradiction
  intro no
  apply fail
  intro a b dep
  rcases lengths G (width a b G.give) (width a b G.take) fin ports with ⟨l,t,h⟩|grow
  · obtain ⟨s,ground,good|⟨v,bad⟩⟩ := realize h
    · exact ⟨s,t,good⟩
    · exact False.elim (no (Cyclic.conflict fin ports dep ground bad))
  · exact False.elim (no (Growth.counter fin ports dep grow))

theorem failure (fin : FiniteGraph V) (ports : FiniteGraph E)
    (fail : ¬ Schedulable D G) : Counter D G :=
  counter fin ports (fun h => fail (Cyclic.synchronize fin h))

theorem schedule_iff (fin : FiniteGraph V) (ports : FiniteGraph E) :
    Schedulable D G ↔ Complete D G := by
  refine ⟨fun ok => Classical.byContradiction fun no => ?_,Cyclic.synchronize fin⟩
  obtain ⟨m,_,h,bad⟩ := counter fin ports no
  exact bad ((Offset.iff_order ok).mp (h 0).test).omega

theorem criterion (fin : FiniteGraph V) (ports : FiniteGraph E)
    (R : (V → Option Tm) → Prop)
    (lo : ∀ p, Literal D r G p → R p) (hi : ∀ p, R p → At D r G p) :
    (∀ p, R p ↔ AtOrder r G.d p) ↔ Schedulable D G := by
  constructor
  · intro eq
    apply Classical.byContradiction
    intro no
    obtain ⟨_,_,h,bad⟩ := failure fin ports no
    exact bad ((eq _).mp (lo _ (h r))).omega
  · intro ok p
    exact ⟨fun h => (Offset.iff_order ok).mp (hi p h),fun h => lo p (Literal.ordinary D h)⟩

theorem normalTest (fin : FiniteGraph V) (ports : FiniteGraph E) (r : Nat) :
    (∀ m : V → Tm, (∀ u, (m u).Normal) →
      Literal D r G (fun u => some (m u)) → Unbounded G.d (fun u => some (m u))) ↔
    Schedulable D G := by
  constructor
  · intro testAll
    apply Classical.byContradiction
    intro no
    obtain ⟨m,norm,h,bad⟩ := failure fin ports no
    exact bad (testAll m norm (h r))
  · exact fun ok _ _ h => ((Offset.iff_order ok).mp h.test).omega

/-- Higher orders can never repair a failed universal bound on ordinary
sharing. A single counterexample already passes at the bottom order. -/
theorem separation (fin : FiniteGraph V) (ports : FiniteGraph E) :
    Counter D G ↔ ¬ Schedulable D G := by
  refine ⟨?_,failure fin ports⟩
  rintro ⟨_,_,lit,no⟩ h
  exact no ((Offset.iff_order h).mp (lit 0).test).omega

end TLCA12.Offset.Cyclic
