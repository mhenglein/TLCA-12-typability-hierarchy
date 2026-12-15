import FomegaCollapse.Spine

namespace TLCA12.Offset.Pattern.WalkRay
open FomegaCollapse Spine

/-- Compose powers of the same substitution at any kind, without an order bound. -/
theorem iterate_add {K : List Kind} {k : Kind} (s : KSub K K) (i n : Nat) (A : Con K k) :
    iterate s i (iterate s n A) = iterate s (i+n) A := by
  rw [Nat.add_comm]
  induction i with
  | zero => rfl
  | succ _ ih => exact congrArg (Con.sub s) ih

end TLCA12.Offset.Pattern.WalkRay
