import TLCA12.DecisionTagBound
import TLCA12.DecisionTest

/-! The bit length of each finite answer grows at most quadratically
in the length of the supplied vertex enumeration. -/
namespace TLCA12.Offset.Pattern.Decision
variable {V : Type} {x y z a b c d v u : V} {i j k l : Int}
variable {m n : Nat}

namespace Price

def Bounded (m : Nat) : Price → Prop
  | .fixed i => i.natAbs ≤ m
  | _ => True

variable {p q : Price}

theorem Bounded.up (h : Bounded m p) (a : m ≤ n) : Bounded n p := by
  cases p <;> simp [Bounded] at * <;> omega

theorem Bounded.either (h : Bounded m p) (g : Bounded m q) :
    Bounded m (p.either q) := by
  cases p <;> cases q <;> simp [Bounded,Price.either] at * <;> omega

theorem Bounded.plus (h : Bounded m p) (g : Bounded n q) :
    Bounded (m+n) (p.plus q) := by
  cases p <;> cases q <;> simp [Bounded,Price.plus] at * <;> omega

theorem Bounded.loop (p : Price) : Bounded 0 p.loop := by
  cases p with
  | empty | unbounded => simp [Price.loop,Bounded]
  | fixed i => rw [Price.loop];split <;> simp [Bounded]

theorem Bounded.collect {f : V → Price} {xs : List V} (h : ∀ v, Bounded m (f v)) :
    Bounded m (collect xs f) := by
  induction xs with
  | nil => trivial
  | cons v xs ih => exact (h v).either ih

end Price

theorem Tag.Bounded.price {p : Tag} (h : Tag.Bounded m p) (s : Bool) :
    Price.Bounded m (p.price s) := by
  cases p <;> cases s <;> simp [Tag.price,Tag.Bounded,Price.Bounded,weight] at * <;> omega

theorem costUpdate {t : Table V} (h : ∀ x y, Price.Bounded m (t x y)) (v x y : V) :
    Price.Bounded (m+m) (update t v x y) :=
  ((h x y).up (by omega)).either (((h x v).plus (Price.Bounded.loop _)).plus (h v y))

theorem costCompute {t : Table V} (h : ∀ x y, Price.Bounded (2^m) (t x y))
    (xs : List V) (x y : V) : Price.Bounded (2^(m+xs.length)) (compute t xs x y) := by
  induction xs generalizing x y with
  | nil => exact h _ _
  | cons v xs ih =>
    rw [List.length_cons,← Nat.add_assoc,Nat.pow_succ,Nat.mul_two]
    exact costUpdate ih v x y

namespace Input
variable [DecidableEq V] {D : Input V}

theorem firstBound (fin : D.Full) (s : Bool) (x y : V) :
    Price.Bounded (2^(2 * D.vertices.length^2 + 1)) (D.one s D.links x y) := by
  rw [Nat.pow_succ,Nat.mul_two]
  apply Price.Bounded.collect
  intro p
  exact ((linkBound fin _ _).price s).plus (((linkBound fin _ _).price s).either
    ((linkBound fin _ _).price s))

theorem limitBound (fin : D.Full) (s : Bool) (x y : V) :
    Price.Bounded (2^(2 * D.vertices.length^2 + 1 + D.vertices.length))
      (D.limits s D.links x y) := by
  rw [limits,stages_eq fin]
  exact costCompute (firstBound fin s) _ x y

end Input
end TLCA12.Offset.Pattern.Decision
