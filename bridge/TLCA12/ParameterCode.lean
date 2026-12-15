import TLCA12.ParameterTree

/-! A direct solution. Each hole has a short description of a
subtree. The right reading of the code is the incremented tree. -/
namespace TLCA12.Offset.Pattern.Parameter.Compact
open FomegaCollapse Scheme SpanTest Mismatch Mismatch.Selector
variable {V W : List Kind} {i j : Kind} {n : Nat}

def fill : (n : Nat) → Con V (Reg n) → Nat → Ty V
  | 0, f, _ => f
  | n+1, f, i => if i = n+1 then tree n (part f true) else fill n (part f false) i

theorem fill_ok {f : Con V (Reg n)} (h : f.Fits 3) (i : Nat) : (fill n f i).Fits 3 := by
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [fill]
    split
    · exact tree_ok (part_ok h (by decide) true)
    · exact ih (part_ok h (by decide) false)

theorem fill_sub (f : Con V (Reg n)) (s : KSub V W) (i : Nat) :
    (fill n f i).sub s = fill n (f.sub s) i := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [fill,fill]
    split
    · rw [tree_sub,part_sub]
    · rw [ih,part_sub]

theorem sections (f : Con V (Reg (n+1))) :
    (lhs n).read (fill (n+1) f) = (lhs n).read (fill n (part f false)) ∧
    (rhs n).read (fill (n+1) f) = (rhs n).read (fill n (part f false)) :=
  reads (fun i t => ite_eq_right (by omega : i ≠ n+1))

theorem read_left (f : Con V (Reg n)) :
    ((lhs n).read (fill n f)).Conv (tree n f) := by
  induction n with
  | zero => exact .refl _
  | succ n ih =>
    rw [lhs,Form.read,Form.read,(sections f).1,fill,ite_eq_left rfl]
    exact (Con.Conv.arr (ih _) (.refl _)).trans (tree_split f).symm

theorem read_right (f : Con V (Reg n)) :
    (tree n (carry n f)).Conv ((rhs n).read (fill n f)) := by
  induction n with
  | zero => exact .refl _
  | succ n ih =>
    rw [rhs,Form.read,Form.read,(sections f).2,fill,ite_eq_left rfl]
    exact (tree_split _).trans (.arr (tree_test (carry_part f false))
      ((tree_test (carry_part f true)).trans (ih _)))

abbrev ctx (n : Nat) := [Reg n]
abbrev reg (n : Nat) : Con (ctx n) (Reg n) := .var .top
abbrev code (n : Nat) := fill n (reg n)

def tick (n : Nat) : KSub (ctx n) (ctx n)
  | _, .top => carry n (reg n)
  | _, .old x => nomatch x

theorem correct (n : Nat) : Pairs.Holds (code n) (tick n) KSub.identity (lhs n) (rhs n) := by
  rw [Pairs.Holds,Con.sub_id,← read_sub]
  have h : (fun x => (code n x).sub (tick n)) = fill n (carry n (reg n)) :=
    funext (fill_sub (reg n) (tick n))
  rw [h]
  exact (read_left _).trans (read_right _)

theorem reg_ok (n : Nat) : (reg n).Fits 2 := bank_low n (Nat.zero_le _)

theorem tick_ok (n : Nat) : KSub.Fits 2 (tick n) := by
  intro j x _
  cases x with
  | top => exact carry_ok (reg_ok _)
  | old y => cases y

theorem code_ok (n i : Nat) : (code n i).Fits 3 :=
  fill_ok ((reg_ok n).mono (by decide)) i

end TLCA12.Offset.Pattern.Parameter.Compact
