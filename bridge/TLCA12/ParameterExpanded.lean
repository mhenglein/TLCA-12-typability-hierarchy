import TLCA12.ParameterFreedom

/-! Two equivalences used by the two-action construction. The first
allows different source contexts. The second retains the prescribed
endpoints and forgets only the cost of the derivation. -/
namespace TLCA12.Offset.Pattern.Parameter.Motion
open TLCA12.Cost FomegaCollapse Spine Scheme SpanTest Mismatch Mismatch.Selector Compact
variable {V W Z K : List Kind} {n r : Nat}

theorem expanded_iff (f : Con V (Reg n)) (g : Con W (Reg n))
    (v : KSub V Z) (w : KSub W Z) :
    ((sat n f).sub v).Conv ((sat n g).sub w) ↔ Test _ (f.sub v) (g.sub w) := by
  rw [sat_sub,sat_sub]
  refine ⟨?_,sat_conv⟩
  intro h
  exact chain (reverseTest (sat_test _)) (chain (fromConv h) (sat_test _))

theorem written_iff {f : Nat → Ty K} {s t : KSub K K} (hn : 0 < n)
    (o : ∀ i, (f i).Fits r) (x : KSub.Fits r s) (y : KSub.Fits r t) :
    (∃ p, Written r [((lhs n).read f).sub s] (.var 0) (((rhs n).read f).sub t) p) ↔
      Pairs.Holds f s t (lhs n) (rhs n) := by
  constructor
  · exact fun h => from_use hn (writable.mpr h)
  · intro e
    have a := (Form.read.ok o (lhs n)).sub x
    have b := (Form.read.ok o (rhs n)).sub y
    exact ⟨_,.conv (.var rfl a) e b⟩

end TLCA12.Offset.Pattern.Parameter.Motion
