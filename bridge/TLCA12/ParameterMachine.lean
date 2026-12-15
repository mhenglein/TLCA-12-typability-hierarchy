import TLCA12.ParameterFinalRow

/-! Track the order of all entries, the maximum cost of an image and
the square at every kind. A square for open symbols implies commutation
on every proper type in the question. -/
namespace TLCA12.Offset.Pattern.Parameter.Motion
open TLCA12.Cost FomegaCollapse Spine Scheme SpanTest Mismatch Mismatch.Selector Compact
variable {V W Z K : List Kind} {i j k : Kind}
variable {a b h jn n m p q r u L : Nat}

def mass : List Kind → Nat
  | [] => 0
  | k :: K => 2^(args k) + mass K

theorem args_reg (n : Nat) : args (Reg n) = n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg Nat.succ ih

theorem mass_env (q : Nat) (xs : List Nat) :
    mass (Pattern.env (Reg q) xs) = xs.length * 2^q := by
  induction xs with
  | nil => exact (Nat.zero_mul _).symm
  | cons i xs ih =>
    change 2^args (Reg q) + mass (Pattern.env (Reg q) xs) = _
    rw [args_reg,ih,List.length_cons,Nat.succ_mul,Nat.add_comm]

structure Machine (q c : Nat) (s t : KSub V V) : Prop where
  low : Bounded 2 V
  header : ∀ i ∈ V, kinds i ≤ 6*q+1
  left : KSub.Fits 2 s
  right : KSub.Fits 2 t
  price : ∀ ⦃i⦄ (x : KVar V i), size (s x) ≤ c ∧ size (t x) ≤ c
  square : ∀ ⦃i⦄ (x : KVar V i), ((s x).sub t).Conv ((t x).sub s)
  registers : ∀ i ∈ V, ∃ a ≤ q, i = Reg a

variable {s t : KSub V V} {c : Nat}

theorem Machine.comm (u : Machine q c s t) : Commute s t := by
  intro x
  rw [Con.sub_sub,Con.sub_sub]
  exact Con.sub_congr _ u.square

def bound (q : Nat) := 6*q+1

def imageCost (q : Nat) :=
  layer q (reading q (bound q)) + 8*q + (8*q*q+20*q+3)

theorem imageCost_ends (q : Nat) : 8*q*q+20*q+3 ≤ imageCost q :=
  Nat.le_add_left _ _

theorem imageCost_layer (q : Nat) :
    layer q (reading q (bound q)) + 8*q ≤ imageCost q :=
  Nat.le_add_right _ _

theorem name_size {xs : List Nat} {i : Nat} (d : Kind) (h : i ∈ xs) :
    size (Pattern.name d xs i) = 1 := by
  induction xs with
  | nil => cases h
  | cons y ys ih =>
    rw [Pattern.name]
    split
    · rfl
    · rename_i z
      erw [size_ren]
      exact ih ((List.mem_cons.mp h).resolve_left (Ne.symm z))

theorem put_price {b : Nat → Con V i} (h : ∀ p, size (b p) ≤ c)
    (xs : List Nat) (x : KVar (Pattern.env i xs) j) :
    size (Pattern.put b xs x) ≤ c := by
  induction xs with
  | nil => cases x
  | cons v xs ih =>
    cases x with
    | top => exact h v
    | old x => exact ih x

end TLCA12.Offset.Pattern.Parameter.Motion
