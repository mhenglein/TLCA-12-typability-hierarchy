import TLCA12.PatternUniformIff
import TLCA12.PatternTurn

/-! A simultaneous minimum for one variable judgement. Count the two
visible arrow trees before choosing any types for the holes. -/
namespace TLCA12.Offset.Pattern
open FomegaCollapse Scheme SpanTest
variable {V X : Type} {K W : List Kind} {i : Kind} {xs : List V}
namespace Pairs
variable {ps : Pairs X} {r : Nat} {a b : Form X}

def Separates (a b : Form X) := (∃ r, Test a b r) ∧ ¬ Test a b 0

theorem necessary (h : Separates a b) :
    4 ≤ count a + count b ∧ ¬∃ x, Unary.Only x a ∧ Unary.Only x b := by
  obtain ⟨⟨r,t⟩,n⟩ := h
  refine ⟨Nat.le_of_not_gt (fun e => n (lower e t)),?_⟩
  rintro ⟨x,p,q⟩
  exact n (Unary.oneName p q t)

def left : Form Bool := .arr (.hole true) (.arr (.hole false) (.hole false))
def right : Form Bool := .arr (.arr (.hole false) (.hole true)) (.hole false)

theorem turns : Test left right r ↔ Turn r := by
  constructor
  · rintro ⟨K,f,s,t,d,ff,fs,ft,c,h⟩
    exact ⟨K,s,t,f true,f false,d,fs,ft,c,ff _,ff _,h⟩
  · rintro ⟨K,s,t,A,B,d,fs,ft,c,fa,fb,h⟩
    refine ⟨K,(fun b => if b then A else B),s,t,d,?_,fs,ft,c,h⟩
    intro b
    cases b
    · exact fb
    · exact fa

theorem minimum :
    Test left right 1 ∧ Separates left right ∧ count left + count right = 4 := by
  have p := turns.mpr Turn.one
  exact ⟨p,⟨⟨1,p⟩,fun h => Turn.zero (turns.mp h)⟩,rfl⟩

end Pairs
end TLCA12.Offset.Pattern
