import TLCA12.Offset

/-! A binary choice on proper types has constructor order one. -/
namespace TLCA12.Offset.Mismatch
open FomegaCollapse

abbrev Flag : Kind := .arr .star (.arr .star .star)

def left (K : List Kind) : Con K Flag := .lam (.lam (.var (.old .top)))
def right (K : List Kind) : Con K Flag := .lam (.lam (.var .top))

theorem leftFit (K : List Kind) : (left K).Fits 1 := ⟨by decide,by decide,Nat.zero_le _⟩
theorem rightFit (K : List Kind) : (right K).Fits 1 := ⟨by decide,by decide,Nat.zero_le _⟩

end TLCA12.Offset.Mismatch
