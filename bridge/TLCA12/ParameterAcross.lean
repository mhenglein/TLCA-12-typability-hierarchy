import TLCA12.ParameterHalve

/-! At the first stage a face is just two proper types. Follow the
low phases as a path, with opposite readings at its two ends. -/
namespace TLCA12.Offset.Pattern.Parameter.Motion
open TLCA12.Cost FomegaCollapse Spine Scheme SpanTest Mismatch Mismatch.Selector Compact
variable {V W Z K : List Kind} {i j k : Kind}
variable {a b h jn n m p q r u L : Nat}

namespace Stage
variable {s t : KSub K K} {X : Stage K 0 h}

def pathCost (q : Nat) := 2*(reading q 7 + 1)

def lineAt (X : Stage K 0 h) (L p : Nat) : Ty K :=
  .arr (X.atEnd L p false) (X.atEnd L p true)

theorem route (r : h+1 < L) (o : X.Small (h+1) 7 L) (e : X.Flow L s t) :
    ∃ f : Nat → Ty K, Path s t f (h+1) L (pathCost (h+1)) (X.lineAt L) := by
  have pos : 0 < L := by omega
  have z : (rest (h+1)).fits (h+1) 7 (X.front 0) := front_ok o pos
  obtain ⟨f,l,u,v⟩ := at_zero z
  refine ⟨f,fun i => (l i).raise ?_,?_,?_,?_,?_⟩
  · have := reading_ge (h+1) 7
    unfold pathCost;omega
  · intro i b
    have c (d : Bool) : Light (reading (h+1) 7 + 1) (X.atEnd L i d) := by
      have m := end_ok o (by omega) pos b d
      exact ⟨m.2.1,Nat.succ_le_succ m.2.2⟩
    exact (c false).pair (c true)
  · rw [u]
    simp only [lineAt,atEnd,Nat.ne_of_lt pos,ite_false,Nat.zero_le,ite_true]
    rfl
  · rw [v]
    simp only [lineAt,atEnd,ite_true]
    rfl
  · intro p b
    exact Con.Conv.arr (e.faces p b false) (e.faces p b true)

end Stage

theorem construction (r : h+1 < 2^m) :
    ∃ (K : List Kind) (s t : KSub K K) (f : Nat → Ty K),
      K.length ≤ 2^m + h*(2^m*(3*h+4)) ∧ mass K ≤ 2^(h+1+m+2) ∧
      Machine (h+1) (imageCost (h+1)) s t ∧
      (∀ i, Light (2^m * Stage.pathCost (h+1)) (f i)) ∧
      (((lhs (h+1+m)).read f).sub s).Conv (((rhs (h+1+m)).read f).sub t) ∧
      Stops t h ∧ ∀ b, Cheap (after t b) (sideBill (h+1) b) := by
  obtain ⟨K,s,t,X,l,z,d,o,e,bill⟩ := Stage.begin_flow r
  obtain ⟨f,w⟩ := Stage.route r o e
  obtain ⟨g,u,v⟩ := short w
  refine ⟨K,s,t,g,l,Nat.le_trans z ?_,d,u,v,bill⟩
  rw [show h+1+m+2 = m+(3+h) by omega,Nat.pow_add 2 m,Nat.pow_add 2 3]
  exact Nat.le_refl _

end TLCA12.Offset.Pattern.Parameter.Motion
