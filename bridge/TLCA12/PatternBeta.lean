import TLCA12.PatternApply

/-! Opening the whole list in one substitution. -/
namespace TLCA12.Offset.Pattern
open FomegaCollapse Scheme SpanTest
variable {V : Type} {K W : List Kind} {i : Kind} {xs : List V}

def inst (p : V → Ty W) (u : KSub K W) :
    (xs : List V) → KSub (kinds xs ++ K) W
  | [] => u
  | x::xs => fun ⦃_⦄ y => match y with
    | .top => p x
    | .old z => inst p u xs z

theorem beta (u : KSub K W) (p : V → Ty W) (a : Con (kinds xs ++ K) i) :
    (apps p xs ((lambdas xs a).sub u)).Conv (a.sub (inst p u xs)) := by
  induction xs generalizing i with
  | nil => exact .refl _
  | cons x xs ih =>
    change Con (.star :: (kinds xs ++ K)) i at a
    have e := ih (i := .arr .star i) (.lam a)
    refine (Con.Conv.ap e (.refl (p x))).trans ?_
    have eq : (a.sub ((inst p u xs).lift .star)).openAt (p x) =
        a.sub (inst p u (x::xs)) := by
      rw [Con.openAt,Con.sub_sub]
      congr 1
      funext i y
      cases y with
      | top => rfl
      | old z => exact Con.open_wk (inst p u xs z) (p x)
    rw [← eq]
    exact .beta _ _

theorem inst.outer (p : V → Ty W) (u : KSub K W) (xs : List V) (z : KVar K i) :
    inst p u xs (SpanTest.outer K (kinds xs) z) = u z := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact ih

theorem inst.slot (p : V → Ty W) (u : KSub K W) (v : V) (h : v ∈ xs) :
    (SpanTest.slot K xs v).sub (inst p u xs) = p v := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    rw [SpanTest.slot]
    split
    · rename_i e
      subst x
      rfl
    · rename_i ne
      have e := ih ((List.mem_cons.mp h).resolve_left (Ne.symm ne))
      erw [Con.ren_eq_sub,Con.sub_sub]
      exact e

end TLCA12.Offset.Pattern
