import TLCA12.RayTestReduce
import TLCA12.RayTestTurn

/-! A pair of finite walks or a consistent backward ray is a
complete test when each term family uses finitely many branching
ancestors per vertex. The ambient wiring is arbitrary. -/
namespace TLCA12.Offset.RayTest
open FomegaCollapse Scheme Network Adapter WalkTest CrossTest PairShape.Probe

variable {X V E : Type} {D : Alphabet X} {G : Diagram V E X}
  {s t : List X} {p : List E} {e : E} {u v : V} {x : X} {i j n : Nat}

variable [DecidableEq X] {m : V → Option Tm}

theorem agreement_iff : Agreement D G ↔ Pairs D G ∧ ∀ x, ¬ Ray G x := by
  constructor
  · rintro ⟨p,h⟩
    exact ⟨p,fun x r => ray_test.mpr r (h x)⟩
  · rintro ⟨p,h⟩
    exact ⟨p,fun x => Classical.byContradiction fun a => h x (ray_test.mp a)⟩

theorem sparseOrder (fin : FiniteInputs G) (ok : Agreement D G) (f : Sparse G m)
    (a : At D i G m) : AtOrder i G.d m := by
  apply byUse _ a
  apply (RayTest.schedule_iff (G := trim G (Used G m)) fin).mpr
  refine ⟨down ok.1,fun x => (policies_iff f).mp ?_⟩
  exact fun Q used => ok.2 x Q (fun v e h => (slot.mp (used v e h)).1)

theorem smallCounter (fin : FiniteInputs G) (bad : ¬ Agreement D G) :
    ∃ z : V → Tm, Small (Used G (fun v => some (z v))) ∧ (∀ v, (z v).Normal) ∧
      (∀ r, Dual.Literal D r G (fun v => some (z v))) ∧
      ¬ Unbounded G.d (fun v => some (z v)) := by
  obtain ⟨R,no⟩ := Classical.not_forall.mp (mt (reduced fin).mpr bad)
  have w : Small R := Classical.byContradiction (fun a => no fun h => False.elim (a h))
  obtain ⟨z,n,b,h⟩ := (separation (D := D) (G := trim G R) fin w.few).mpr (fun s => no fun _ => s)
  obtain ⟨ρ,l⟩ := pick G R
  exact ⟨fun v => (z v).ren (ρ v),w.mono (l.support z),fun v => renNormal (n v) _,
    fun r => l.inflateLiteral (b r),fun o => h (l.reflect o)⟩

theorem sparseCriterion (fin : FiniteInputs G) (r : Nat)
    (P : (V → Option Tm) → Prop)
    (lo : ∀ p, Dual.Literal D r G p → P p) (hi : ∀ p, P p → At D r G p) :
    (∀ p, Sparse G p → (P p ↔ AtOrder r G.d p)) ↔ Pairs D G ∧ ∀ x, ¬ Ray G x := by
  rw [← agreement_iff]
  constructor
  · intro all
    apply Classical.byContradiction
    intro bad
    obtain ⟨_,w,_,b,h⟩ := smallCounter fin bad
    exact h ((all _ w.few).mp (lo _ (b r))).omega
  · exact fun ok p f => ⟨fun a => sparseOrder fin ok f (hi p a),fun a => lo _ (.ordinary D a)⟩

theorem smallTest (fin : FiniteInputs G) (r : Nat) :
    (∀ z : V → Tm, Small (Used G (fun v => some (z v))) → (∀ v, (z v).Normal) →
      Dual.Literal D r G (fun v => some (z v)) → Unbounded G.d (fun v => some (z v))) ↔
    Pairs D G ∧ ∀ x, ¬ Ray G x := by
  rw [← agreement_iff]
  constructor
  · intro all
    apply Classical.byContradiction
    intro bad
    obtain ⟨_,w,n,b,h⟩ := smallCounter fin bad
    exact h (all _ w n (b r))
  · exact fun ok _ w _ h => (sparseOrder fin ok w.few h.test).omega

omit [DecidableEq X] in
theorem Comb.ordinary {f : Nat → Nat} {A : Alphabet Unit}
    {z : Nat × Nat → Option Tm} (w : Sparse (Comb.graph f) z)
    (a : At A i (Comb.graph f) z) :
    AtOrder i (Comb.graph f).d z :=
  sparseOrder (Comb.finite f) ⟨Comb.pairs f A,fun _ => Comb.policies f⟩ w a

end TLCA12.Offset.RayTest
