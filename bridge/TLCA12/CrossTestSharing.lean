import TLCA12.CrossTestHelly
import TLCA12.CrossTestRefute

/-! Pairwise endpoints always give a necessary condition. When the shortest
endings are bounded at each vertex, this is also sufficient on infinite graphs. -/
namespace TLCA12.Offset.CrossTest
open FomegaCollapse Scheme Return WalkTest

variable {X V E : Type} {D : Alphabet X} {G : Diagram V E X}
  {s t : List X} {p : List E} {e : E} {v : V} {K : List Kind} {r : Nat}

variable {q h : List E} {w : List (E ⊕ E)} {f : E}

open Network PairShape.Probe

theorem counter (fin : FiniteInputs G) (bad : ¬ Pairs D G) : Cyclic.Counter D G := by
  classical
  apply Classical.byContradiction
  intro no
  apply bad
  apply both_iff.mpr
  intro v p q l u
  by_cases hp : p = []
  · by_cases hq : q = []
    · subst p q
      exact ⟨[],⟨[],.refl _⟩,[],.refl _⟩
    · obtain ⟨t,r,s⟩ := Classical.byContradiction fun fail : ¬ Roots D G q p =>
        no (separate fin ⟨v,u,l⟩ hq fail)
      exact ⟨t,s,r⟩
  · exact Classical.byContradiction fun fail => no (separate fin ⟨v,l,u⟩ hp fail)

theorem sharing (fin : FiniteInputs G) (b : ShortEnds D G)
    (R : (V → Option Tm) → Prop)
    (lo : ∀ m, Dual.Literal D r G m → R m) (hi : ∀ m, R m → At D r G m) :
    (∀ m, R m ↔ AtOrder r G.d m) ↔ Pairs D G := by
  classical
  constructor
  · intro eq
    apply Classical.byContradiction
    intro fail
    obtain ⟨_,_,lit,no⟩ := counter fin fail
    exact no ((eq _).mp (lo _ (lit r))).omega
  · intro h m
    have ok := (schedule fin).mpr ⟨b,h⟩
    exact ⟨fun g => (Offset.iff_order ok).mp (hi _ g),fun g => lo _ (.ordinary D g)⟩

theorem testNormal (fin : FiniteInputs G) (b : ShortEnds D G) (r : Nat) :
    (∀ m : V → Tm, (∀ u, (m u).Normal) →
      Dual.Literal D r G (fun u => some (m u)) → Unbounded G.d (fun u => some (m u))) ↔
    Pairs D G := by
  classical
  constructor
  · intro all
    apply Classical.byContradiction
    intro fail
    obtain ⟨m,n,lit,no⟩ := counter fin fail
    exact no (all m n (lit r))
  · intro h m _ sol
    exact ((Offset.iff_order ((schedule fin).mpr ⟨b,h⟩)).mp sol.test).omega

end TLCA12.Offset.CrossTest
