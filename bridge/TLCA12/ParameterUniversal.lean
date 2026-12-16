import TLCA12.ParameterEmbed

/-! One canonical parameter for each order, subject to a fixed
arity restriction on its kind tree. Internal kinds are unrestricted
apart from the original order bound. -/
namespace TLCA12.Offset.Pattern.Parameter.Arity
open FomegaCollapse Scheme SpanTest Mismatch
variable {V W Z K : List Kind} {i j k : Kind} {r n : Nat}

abbrev Tri (i : Kind) := Kind.arr i (.arr i (.arr i .star))

/-- Arity at most three throughout. A ternary node must have
a functional input, so all order-one nodes have arity at most two. -/
inductive Allowed : Kind → Prop where
  | atom : Allowed .star
  | one {i : Kind} : Allowed i → Allowed (.arr i .star)
  | two {i j : Kind} : Allowed i → Allowed j → Allowed (.arr i (.arr j .star))
  | three {i j k : Kind} : Allowed i → Allowed j → Allowed k →
      2 ≤ (Kind.arr i (.arr j (.arr k .star))).order →
      Allowed (.arr i (.arr j (.arr k .star)))

def U : Nat → Kind
  | 0 => .star
  | 1 => Flag
  | n+2 => Tri (U (n+1))

theorem U_order (n : Nat) : (U n).order = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    cases n with
    | zero => rfl
    | succ n => rw [U]; simp only [Kind.order,ih]; omega

theorem U_allowed (n : Nat) : Allowed (U n) := by
  induction n with
  | zero => exact .atom
  | succ n ih =>
    cases n with
    | zero => exact .two .atom .atom
    | succ n =>
      have l := U_order (n+2)
      exact .three ih ih ih (show 2 ≤ (U (n+2)).order by omega)

theorem ground (e : i.order = 0) : i = .star := by
  cases i with
  | star => rfl
  | arr => simp only [Kind.order] at e; omega

theorem universal_one (p : Allowed i) (h : i.order ≤ 1) (t : 1 ≤ r) :
    Nonempty (Retract r i Flag) := by
  have u : Flag.order ≤ r := t
  have v : (Kind.arr .star .star).order ≤ r := t
  cases p with
  | atom => exact ⟨(Retract.pad v).seq (Retract.pad u)⟩
  | @one a =>
    simp only [Kind.order] at h
    obtain rfl := ground (i := a) (by omega)
    exact ⟨Retract.pad u⟩
  | @two a b =>
    simp only [Kind.order] at h
    obtain rfl := ground (i := a) (by omega)
    obtain rfl := ground (i := b) (by omega)
    exact ⟨Retract.id _ _⟩
  | three _ _ _ e => omega

theorem universal (p : Allowed i) (h : i.order ≤ n) (t : n ≤ r) :
    Nonempty (Retract r i (U n)) := by
  induction n generalizing i with
  | zero =>
    obtain rfl := ground (Nat.eq_zero_of_le_zero h)
    exact ⟨Retract.id _ _⟩
  | succ n ih =>
    cases n with
    | zero => exact universal_one p h t
    | succ n =>
      have recode {a : Kind} (v : Allowed a) (e : a.order ≤ n+1) :=
        ih v e (by omega)
      have o := U_order (n+1)
      have m : (Kind.arr (U (n+1)) .star).order ≤ r := by simp only [Kind.order]; omega
      have l : (Kind.arr (U (n+1)) (.arr (U (n+1)) .star)).order ≤ r := by
        simp only [Kind.order]; omega
      have z : (U (n+2)).order ≤ r := by rw [U_order]; exact t
      have b := Nat.le_trans h t
      let e := Retract.id r .star
      cases p with
      | atom => exact ⟨((Retract.pad m).seq (Retract.pad l)).seq (Retract.pad z)⟩
      | one a =>
        obtain ⟨u⟩ := recode a (by simp only [Kind.order] at h; omega)
        exact ⟨((u.arrow e b m).seq (Retract.pad l)).seq (Retract.pad z)⟩
      | two a c =>
        simp only [Kind.order] at h
        obtain ⟨u⟩ := recode a (by omega)
        obtain ⟨v⟩ := recode c (by omega)
        exact ⟨(u.arrow (v.arrow e (Nat.max_le.mp b).2 m) b l).seq (Retract.pad z)⟩
      | three a c d _ =>
        simp only [Kind.order] at h
        obtain ⟨u⟩ := recode a (by omega)
        obtain ⟨v⟩ := recode c (by omega)
        obtain ⟨w⟩ := recode d (by omega)
        have y := (Nat.max_le.mp b).2
        exact ⟨u.arrow (v.arrow (w.arrow e (Nat.max_le.mp y).2 m) y l) b z⟩

end TLCA12.Offset.Pattern.Parameter.Arity
