import TLCA12.ParameterScale

/-! The last hole alone forces exponential cost at every fixed cap.
The ambient context and the actions do not enter the per-hole bound. -/
namespace TLCA12.Offset.Pattern.Parameter.Reuse
open TLCA12.Cost FomegaCollapse Spine Scheme SpanTest Mismatch Mismatch.Selector Raw Compact
variable {K V W : List Kind} {i j k : Kind} {s t : KSub K K}
variable {n p q b h m : Nat} {f : Nat → Ty K}

theorem hole (v : (((lhs n).read f).sub s).Conv ((rhs n).read f))
    (i : Nat) (l : i < n) (ok : (f (i+1)).Fits 3) (u : uses (f (i+1)) ≤ h) :
    2^i ≤ size (f (i+1)) ^ (h+1) :=
  Nat.le_trans (Third.weight_hole v i l ok) (price _ u (leaves_cost _))

def Cap (n h m : Nat) :=
  ∃ (K : List Kind) (f : Nat → Ty K) (s : KSub K K) (p : Nat),
    Charge.Bill n 3 f s p ∧ (∀ i ≤ n, uses (f i) ≤ h) ∧ Charge.total n f s p ≤ m

theorem Cap.forget (u : Cap n h m) : Raw.CostAt n 3 m := by
  obtain ⟨V,g,t,a,⟨d,o,b,y⟩,_,e⟩ := u
  exact ⟨V,g,t,a,d,o,b,y,e⟩

theorem lower (hn : 0 < n) (u : Cap n h m) : 2^(n-1) ≤ m ^ (h+1) := by
  obtain ⟨V,g,t,a,q,b,e⟩ := u
  have z : n-1+1 ≤ n := by omega
  have y := hole (actual hn q.use) (n-1) z (q.2.1 _) (b _ z)
  apply Nat.le_trans y
  apply Nat.pow_le_pow_left
  have l : size (g (n-1+1)) ≤ fillSize n g := by
    have sub (xs : List Nat) (u : n-1+1 ∈ xs) :
        size (g (n-1+1)) ≤ (xs.map (fun i => size (g i))).sum := by
      induction xs with
      | nil => cases u
      | cons i xs ih =>
        rw [List.map_cons,List.sum_cons]
        rcases List.mem_cons.mp u with rfl|w
        · exact Nat.le_add_right _ _
        · exact Nat.le_trans (ih w) (Nat.le_add_left _ _)
    exact sub _ (List.mem_range.mpr (by omega))
  rw [Charge.total,Charge.data] at e
  omega

end TLCA12.Offset.Pattern.Parameter.Reuse
