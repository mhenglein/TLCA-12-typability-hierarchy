import TLCA12.SpanTestRigid

/-! One normal self-loop. Both ends meet literally after independent
duplication of the domain parameter and the result parameter. -/
namespace TLCA12.Offset.SpanTest
open FomegaCollapse Scheme Network PairShape

variable {P Q K W : List Kind} {r : Nat} {i : Kind}
  {X V E : Type} {G : Diagram V E X} {p : V → Option Tm} {s t : KSub K K}
  {A : V → Con K .star} {B : E → Con K .star}

namespace Example

abbrev Env := [Kind.star,Kind.star]

def x : Con Env .star := .var .top
def y : Con Env .star := .var (.old .top)

def send : KSub Env Env
  | _,.top => .arr x x
  | _,.old z => .var (.old z)

def receive : KSub [.star] [.star]
  | _,.top => .arr (.var .top) (.var .top)
  | _,.old z => nomatch z

def takeIn := extend receive [.star]
def output := Con.arr x (.arr y y)
def input := Con.arr (.arr x x) y
def meeting := Con.arr (.arr x x) (.arr y y)
def program : Tm := .lam (.lam (.ap (.var 2) (.lam (.var 2))))
def loop : Diagram Unit Unit Unit := ⟨fun _ => [()],id,fun _ => [],fun _ => []⟩
def labels (_ : Unit) := some program

theorem fs (r : Nat) : KSub.Fits r send := by
  intro j z a
  cases z with
  | top => exact ⟨Nat.zero_le _,Nat.zero_le _⟩
  | old _ => exact a

theorem fr (r : Nat) : KSub.Fits r receive := by
  intro j z _
  cases z with
  | top => exact ⟨Nat.zero_le _,Nat.zero_le _⟩
  | old z => cases z

theorem commute : Commute send takeIn := by
  intro T
  rw [Con.sub_sub,Con.sub_sub]
  apply Con.sub_congr
  intro j z
  cases z with
  | top => exact .refl _
  | old z =>
    cases z with
    | top => exact .refl _
    | old z => cases z

theorem matchTypes : output.sub send = meeting ∧ input.sub takeIn = meeting := ⟨rfl,rfl⟩

theorem typing (r : Nat) :
    Common loop labels r send takeIn (fun _ => output) (fun _ => input) := by
  have a : x.Fits r := Nat.zero_le _
  have b : y.Fits r := Nat.zero_le _
  have g : input.Fits r := ⟨⟨a,a⟩,b⟩
  refine ⟨?_,fs r,extendFits (fr r) _,fun _ => ⟨a,b,b⟩,fun _ => g,?_,?_⟩
  · intro k m
    obtain rfl : k = .star := by simpa [Env] using m
    exact Nat.zero_le _
  · intro v t e
    cases e
    exact .lam (.lam (.ap (.var rfl g) (.lam (.var rfl a) a)) b) a
  · intro e
    exact .var rfl ⟨⟨a,a⟩,b,b⟩

theorem split (r : Nat) : Factors r send takeIn := by
  have b : Bounded r [.star] := by
    intro k h
    obtain rfl : k = .star := by simpa using h
    exact Nat.zero_le _
  exact separate b b (fs r) (fr r) (fun ⦃_⦄ _ => rfl)

theorem noOrdinary : ¬ Unbounded loop.d labels := by
  rintro ⟨K,C,sol⟩
  obtain ⟨r,h⟩ := (sol () program rfl).finite_order
  have a := MinBound.balance h (i := 0) (A := C ()) rfl
    (m := 2) (k := 1) (.lam (.lam (.ap .here)))
  omega

theorem normal : program.Normal := by
  exact ⟨trivial,trivial,by intro b e; cases e⟩

theorem one (r : Nat) : One loop labels r :=
  eliminateSupplier (typing r) (split r)

end Example

end TLCA12.Offset.SpanTest
