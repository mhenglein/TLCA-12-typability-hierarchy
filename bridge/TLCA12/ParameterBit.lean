import TLCA12.ParameterCount
import TLCA12.MismatchBlend

/-! A list of n binary constructor arguments can select one of 2^n
entries. Unlike an untyped eta step, pointwise comparison at a function
kind only authorizes conversion once the arguments have been supplied. -/
namespace TLCA12.Offset.Pattern.Parameter
open FomegaCollapse Scheme SpanTest Mismatch Mismatch.Selector
variable {V W K : List Kind} {i j : Kind} {n : Nat}

def Bits : Nat → Type
  | 0 => Unit
  | n+1 => Bool × Bits n

def binary : (n : Nat) → Nat → Bits n
  | 0, _ => ()
  | n+1, i => if i < 2^n then (false,binary n i) else (true,binary n (i-2^n))

theorem binary_inj {a b : Nat} (ha : a < 2^n) (hb : b < 2^n)
    (e : binary n a = binary n b) : a = b := by
  induction n generalizing a b with
  | zero => rw [Nat.pow_zero] at ha hb; omega
  | succ n ih =>
    rw [Nat.pow_succ] at ha hb
    rw [binary,binary] at e
    by_cases l : a < 2^n <;> by_cases r : b < 2^n <;> simp only [l,r,↓reduceIte] at e
    · exact ih (by assumption) (by assumption) (Prod.mk.inj e).2
    · cases e
    · cases e
    · have w := ih (a := a-2^n) (b := b-2^n) (by omega) (by omega) (Prod.mk.inj e).2
      omega

def position : {K : List Kind} → {i : Kind} → KVar K i → Nat
  | _, _, .top => 0
  | _, _, .old x => position x + 1

theorem position_lt (x : KVar K i) : position x < K.length := by
  induction x with
  | top => exact Nat.succ_pos _
  | old y ih => exact Nat.succ_lt_succ ih

theorem position_inj {x y : Slot K} (h : position x.2 = position y.2) : x = y := by
  obtain ⟨i,x⟩ := x
  obtain ⟨j,y⟩ := y
  induction K with
  | nil => cases x
  | cons k K ih =>
    cases x <;> cases y
    · rfl
    · cases h
    · cases h
    · exact congrArg (fun z : Slot K => (⟨z.1,.old z.2⟩ : Slot (k :: K)))
        (ih _ _ (Nat.succ.inj h))

def address (n : Nat) (x : Slot K) := binary n (position x.2)

theorem address_inj (sz : K.length ≤ 2^n) {x y : Slot K}
    (h : address n x = address n y) : x = y :=
  position_inj (binary_inj (Nat.lt_of_lt_of_le (position_lt x.2) sz)
    (Nat.lt_of_lt_of_le (position_lt y.2) sz) h)

theorem reverseTest {a b : Con V j} (e : Test j a b) : Test j b a := by
  induction j generalizing V with
  | star => exact Con.Conv.symm e
  | arr i j _ ih => exact fun {_} u x => ih (e u x)

theorem testApply {a b : Con V (.arr i j)} (e : Test (.arr i j) a b) (x : Con V i) :
    Test j (a.ap x) (b.ap x) := by
  simpa only [Con.sub_id] using e KSub.identity x

theorem testWeaken {a b : Con V j} (e : Test j a b) (i : Kind) :
    Test j (a.ren (KRen.wk (j := i))) (b.ren KRen.wk) := by
  rw [Con.ren_eq_sub,Con.ren_eq_sub]
  exact move e _

theorem point_ok {a b : Con V j} {q : Con V Flag}
    (hq : q.Fits 2) (ha : a.Fits 2) (hb : b.Fits 2) : (pointwise j q a b).Fits 2 := by
  induction j generalizing V with
  | star => exact ⟨⟨hq,ha⟩,hb⟩
  | arr i j _ ih =>
    have h := ha.order
    have hi : i.order ≤ 2 := by simp only [Kind.order] at h; omega
    exact ⟨h,ih (hq.ren _) ⟨ha.ren _,hi⟩ ⟨hb.ren _,hi⟩⟩

/-- Apply the alternatives all the way to proper kind under the lambdas.
Even a selector which is not a projection sees convertible branches. -/
theorem point_conv (q : Con V Flag) {a b c d : Con V j}
    (u : Test j a c) (v : Test j b d) :
    (pointwise j q a b).Conv (pointwise j q c d) := by
  induction j generalizing V with
  | star => exact .ap (.ap (.refl _) u) v
  | arr i j _ ih =>
    exact .lam (ih _ (testApply (testWeaken (j := .arr i j) u i) (.var .top)) (testApply (testWeaken (j := .arr i j) v i) (.var .top)))

end TLCA12.Offset.Pattern.Parameter
