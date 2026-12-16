import TLCA12.ParameterViews

/-! Reading the opposite side realizes the selector carry, including
the final duplication. Compare registers on arbitrary further arguments. -/
namespace TLCA12.Offset.Pattern.Parameter.Motion
open TLCA12.Cost FomegaCollapse Spine Scheme SpanTest Mismatch Mismatch.Selector Compact
variable {V W Z K : List Kind} {i j k : Kind}
variable {a b h jn n m p q r u L : Nat}

theorem right_rim (n : Nat) (f : Col V n) :
    (Row n).near
      (finish (X := Ground) (Y := Ground) (comb true 0) n (rim false n f))
      (rim true n (carry n f)) := by
  induction n with
  | zero => exact Con.Conv.refl _
  | succ n ih =>
    exact ⟨reverseTest (carry_part f false),Bundle.trans (ih (part f false))
      (rim_near true (reverseTest (carry_part f true)))⟩

theorem right_view (n : Nat) (f : Col V (n+1)) (d : Bool) :
    (Row n).near (view n 0 true d (initial n f))
      (rim d n (part (carry (n+1) f) d)) := by
  rw [initial_rim]
  cases d
  · exact rim_near false (reverseTest (carry_part f false))
  · exact Bundle.trans (right_rim n (part f false))
      (rim_near true (reverseTest (carry_part f true)))

end TLCA12.Offset.Pattern.Parameter.Motion
