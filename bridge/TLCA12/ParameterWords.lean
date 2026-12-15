import TLCA12.ParameterSimulate

/-! Simulate an arbitrary list of actions and reflect arbitrary proper
comparisons in the source context. The empty list is allowed on either side. -/
namespace TLCA12.Offset.Pattern.Parameter.Packing
open TLCA12.Cost FomegaCollapse Spine Scheme SpanTest Mismatch Mismatch.Selector
variable {V W Z K : List Kind} {i j k : Kind}
variable {a b h jn n m p q r u L : Nat}
open Compact Motion Sight

abbrev Actions (K : List Kind) := List (KSub K K)

def composed : Actions K → KSub K K
  | [] => KSub.identity
  | s :: w => fun ⦃_⦄ x => (s x).sub (composed w)

theorem apply_cons (f : Con K k) (s : KSub K K) (w : Actions K) :
    f.sub (composed (s::w)) = (f.sub s).sub (composed w) :=
  (Con.sub_sub _ _ _).symm

def RankedWord : Actions K → Prop
  | [] => True
  | s :: w => KSub.Fits 2 s ∧ RankedWord w

variable {u v : Actions K}

theorem RankedWord.ok (h : RankedWord u) : KSub.Fits 2 (composed u) := by
  induction u with
  | nil => exact fun ⦃_⦄ _ z => z
  | cons s w ih => exact fun ⦃_⦄ x z => (h.1 x z).sub (ih h.2)

namespace Table
variable (D : Table K n)

noncomputable def sends (w : Actions K) := composed (w.map D.send)

theorem simulate_word (h : RankedWord u) {A : Con K i} (o : A.Fits 2) :
    Test _ ((A.sub D.encode).sub (D.sends u)) ((A.sub (composed u)).sub D.encode) := by
  induction u generalizing A with
  | nil =>
    simp only [sends,List.map_nil,composed,Con.sub_id]
    exact fromConv (.refl _)
  | cons s w ih =>
    rw [sends,List.map_cons,apply_cons,apply_cons]
    exact chain (move (D.simulate s o) (D.sends w)) (ih h.2 (o.sub h.1))

theorem word_iff {A B : Ty K} (o : A.Fits 2) (p : B.Fits 2)
    (a : RankedWord u) (b : RankedWord v) :
    ((A.sub D.encode).sub (D.sends u)).Conv ((B.sub D.encode).sub (D.sends v)) ↔
      (A.sub (composed u)).Conv (B.sub (composed v)) := by
  have x : ((A.sub D.encode).sub (D.sends u)).Conv
      ((A.sub (composed u)).sub D.encode) := D.simulate_word a o
  have y : ((B.sub D.encode).sub (D.sends v)).Conv
      ((B.sub (composed v)).sub D.encode) := D.simulate_word b p
  rw [← D.reflect (o.sub a.ok) (p.sub b.ok)]
  exact ⟨fun h => x.symm.trans (h.trans y),fun h => x.trans (h.trans y.symm)⟩

end Table

end TLCA12.Offset.Pattern.Parameter.Packing
