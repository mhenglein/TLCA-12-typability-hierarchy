import TLCA12.RayTestTerm

/-! A single letter acts on a single ground parameter by adding
one argument. This literal action commutes on every pair of letters. -/
namespace TLCA12.Offset.RayTest
open FomegaCollapse Scheme Network Adapter WalkTest CrossTest PairShape.Probe

variable {X V E : Type} {D : Alphabet X} {G : Diagram V E X}
  {s t : List X} {p : List E} {e : E} {u v : V} {x : X} {i j n : Nat}

private def inc : KSub [.star] [.star]
  | _,.top => spine 1
  | _,.old y => nomatch y

private theorem incr (n) : (spine n).sub inc = spine (n+1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [spine,Con.sub,ih]
    rfl

variable [DecidableEq X]

def action (D : Alphabet X) (x : X) (r : Nat) : Action D r [.star] where
  op y := if y = x then inc else KSub.identity
  fits := by
    intro y
    split
    · intro j z _
      cases z with
      | top => exact fits 1 r
      | old w => cases w
    · exact fun ⦃_⦄ _ h => h
  swap := by
    intro y z _ P
    split <;> split
    · exact .refl _
    all_goals simp only [Con.sub_id]; exact .refl _

theorem add (D : Alphabet X) (x : X) (r n : Nat) (s : List X) :
    (action D x r).run s (spine n) = spine (n + s.count x) := by
  induction s generalizing n with
  | nil => rfl
  | cons y s ih =>
    rw [Action.run,List.count_cons]
    change (action D x r).run s ((spine n).sub (if y = x then inc else KSub.identity)) = _
    by_cases eq : y = x
    · rw [ite_eq_left eq,incr,ih]
      simp [eq]
      congr 1
      omega
    · rw [ite_eq_right eq,Con.sub_id,ih]
      simp [eq]

theorem fixed (D : Alphabet X) (x : X) (r : Nat) (s : List X) :
    (action D x r).run s (Fan.name [.star]) = Fan.name [.star] := by
  induction s with
  | nil => rfl
  | cons y s ih => exact ih

end TLCA12.Offset.RayTest
