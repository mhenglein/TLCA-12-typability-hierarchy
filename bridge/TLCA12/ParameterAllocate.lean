import TLCA12.ParameterDuration

/-! A common shape suffices to allocate an entire family. Check all
squares in the old context before extending either substitution. -/
namespace TLCA12.Offset.Pattern.Parameter.Motion
open TLCA12.Cost FomegaCollapse Spine Scheme SpanTest Mismatch Mismatch.Selector Compact
variable {V W Z K : List Kind} {i j k : Kind}
variable {a b h jn n m p q r u L : Nat}

namespace Bundle
variable {x : Bundle} {s t : KSub V V}

def allowed (q : Nat) := layer q (reading q (bound q))

theorem many (h : 0 < L) (d : Machine q (imageCost q) s t)
    {f g : Nat → x.Val V} (u : ∀ i < L, x.fits q (allowed q) (f i))
    (v : ∀ i < L, x.fits q (allowed q) (g i))
    (squ : ∀ i < L, x.near (x.sub (f i) t) (x.sub (g i) s)) :
    ∃ (W : List Kind) (S T : KSub W W) (ρ : KSub V W) (z : Nat → x.Val W),
      W.length = L*x.nodes + V.length ∧ mass W = L*x.weight + mass V ∧
      Machine q (imageCost q) S T ∧
      (∀ i < L, x.fits q 1 (z i)) ∧ (∀ i < L, x.near (x.sub (z i) S) (x.sub (f i) ρ)) ∧
      (∀ i < L, x.near (x.sub (z i) T) (x.sub (g i) ρ)) ∧ x.Follows g t z T L := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt h)
  have a := collect_ok (n := n) (f := f) (fun i l => u i (by omega))
  have b := collect_ok (n := n) (f := g) (fun i l => v i (by omega))
  let y := x.table n
  have e : y.near (y.sub (x.collect n f) t) (y.sub (x.collect n g) s) := by
    unfold y
    rw [collect_sub,collect_sub]
    exact collect_near (fun i h => squ _ (by omega))
  have p := y.images (x.collect n f) s
  have w := y.images (x.collect n g) t
  unfold y at p w
  rw [collect_sub] at p w
  refine ⟨y.over V,y.enlarge (x.collect n f) s,y.enlarge (x.collect n g) t,KRen.toSub y.skip,
    x.takeAt n (y.vars V),?_,?_,extend e d a b,
    fun i _ => take_ok (y.vars_fits V a) i,fun i h => take_collected p (by omega : i ≤ n),
    fun i h => take_collected w (by omega : i ≤ n),follows x n g t⟩
  · rw [length]
    unfold y
    rw [table_nodes]
  · rw [mass_over]
    unfold y
    rw [weight_table]

end Bundle

end TLCA12.Offset.Pattern.Parameter.Motion
