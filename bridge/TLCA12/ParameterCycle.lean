import TLCA12.ParameterFamily
import TLCA12.PatternNames

/-! A cycle of proper parameters with one duplication. The traversal
lemma also applies to codes whose transitions hold only up to beta. -/
namespace TLCA12.Offset.Pattern.Parameter
open FomegaCollapse Spine Scheme SpanTest
variable {K : List Kind} {s t : KSub K K}

variable {r n d : Nat}

theorem cycle_run (hd : 0 < d) (a : Nat → Ty K)
    (step : ∀ i, i < d → ((a i).sub s).Conv
      (if i+1 < d then a (i+1) else .arr (a 0) (a 0))) :
    (iterate s d (a 0)).Conv (.arr (a 0) (a 0)) := by
  have path (i) (h : i < d) : (iterate s i (a 0)).Conv (a i) := by
    induction i with
    | zero => exact .refl _
    | succ i ih =>
      have e := step i (by omega)
      rw [ite_eq_left h] at e
      exact ((ih (by omega)).sub s).trans e
  have e := step (d-1) (by omega)
  rw [ite_eq_right (by omega)] at e
  have c := ((path _ (by omega : d-1 < d)).sub s).trans e
  rwa [← iterate_succ,Nat.sub_add_cancel hd] at c

/-- Use exactly d positions even when a larger order is available. -/
theorem ground_cycle (hd : 0 < d) (r : Nat) :
    ∃ (K : List Kind) (s : KSub K K) (a : Ty K), K.length = d ∧
      Bounded r K ∧ KSub.Fits r s ∧ a.Fits r ∧
      (iterate s d a).Conv (.arr a a) := by
  let xs := List.range d
  let K := TLCA12.Offset.Pattern.env .star xs
  let a := TLCA12.Offset.Pattern.name .star xs
  have ok (i) (hi : i < d) : (a i).Fits r :=
    TLCA12.Offset.Pattern.name.ok (Nat.zero_le _) (List.mem_range.mpr hi)
  let move (i : Nat) := if i+1 < d then a (i+1) else Con.arr (a 0) (a 0)
  let s : KSub K K := TLCA12.Offset.Pattern.put move xs
  refine ⟨K,s,a 0,?_,TLCA12.Offset.Pattern.env.ok xs (Nat.zero_le _),?_,ok 0 hd,?_⟩
  · simp only [K,TLCA12.Offset.Pattern.env,xs,List.length_map,List.length_range]
  · apply TLCA12.Offset.Pattern.put.ok
    intro i
    unfold move
    split
    · exact ok _ ‹_›
    · exact ⟨ok 0 hd,ok 0 hd⟩
  · apply cycle_run hd a
    intro i hi
    rw [show (a i).sub s = move i from TLCA12.Offset.Pattern.name.sub move (List.mem_range.mpr hi)]
    exact .refl _

theorem ground_family (n r : Nat) :
    ∃ K, K.length = 2^n ∧ Equations [(lhs n,rhs n)] r K := by
  obtain ⟨K,s,a,l,b,u,h,e⟩ := ground_cycle (Nat.pow_pos (by decide : 0 < 2) (n := n)) r
  exact ⟨K,l,of_cycle b u h e⟩

/-- Count exact minimum width, with no bound on arity besides the kind order. -/
def Minimum (P : List Kind → Prop) (w : Nat) :=
  (∃ K, K.length = w ∧ P K) ∧ ∀ K, P K → w ≤ K.length

theorem sharp_low (n : Nat) (hr : r ≤ 1) :
    Minimum (Equations [(lhs n,rhs n)] r) (2^n) :=
  ⟨ground_family n r,fun _ e => family_lower hr e⟩

theorem sharp_low_use (hn : 0 < n) (hr : r ≤ 1) :
    Minimum (Usage (lhs n) (rhs n) r) (2^n) := by
  obtain ⟨K,l,e⟩ := ground_family n r
  exact ⟨⟨K,l,e.use⟩,fun _ v => usage_lower hr hn v⟩

end TLCA12.Offset.Pattern.Parameter
