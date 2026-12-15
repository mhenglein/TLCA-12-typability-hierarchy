import TLCA12.ParameterProbe

/-! There is just one finite test per permitted slot. Supply fresh
arguments until the first result of order below the bound, or ground kind. -/
namespace TLCA12.Offset.Pattern.Parameter.Sight
open TLCA12.Cost FomegaCollapse Spine Scheme SpanTest Mismatch Mismatch.Selector
variable {V W Z K : List Kind} {i j k : Kind}
variable {a b h jn n m p q r u L : Nat}

def fresh (f : Con V (.arr i j)) : Con (i :: V) j :=
  (f.ren KRen.wk).ap (.var .top)

theorem fresh_sub (f : Con V (.arr i j)) (s : KSub V W) :
    (fresh f).sub (s.lift i) = fresh (f.sub s) :=
  congrArg (fun g : Con (i :: W) (.arr i j) => g.ap (.var .top)) (Con.sub_wk f s i)

theorem fresh_open (f : Con V (.arr i j)) (x : Con V i) :
    (fresh f).sub (KSub.first x) = f.ap x :=
  congrArg (fun g : Con V (.arr i j) => g.ap x) (cancel f x)

def Check (r : Nat) : (k : Kind) → {V : List Kind} → Con V k → Con V k → Prop
  | .star, _, a, b => a.Conv b
  | .arr i j, _, a, b =>
      if (Kind.arr i j).order < r then a.Conv b else Check r j (fresh a) (fresh b)

theorem Check.agree {a b : Con V k} (u : Check r k a b) : Agree r k a b := by
  induction k generalizing V with
  | star => exact u
  | arr i j _ ih =>
    rw [Check] at u
    split at u
    · exact Agree.exactness u
    · rename_i h
      refine ⟨fun l => (h l).elim,?_⟩
      intro W s x
      have e := ((ih u).sub (s.lift i)).sub (KSub.first x)
      rwa [fresh_sub,fresh_sub,fresh_open,fresh_open] at e

theorem Agree.check {a b : Con V k} (u : Agree r k a b) : Check r k a b := by
  induction k generalizing V with
  | star => exact u
  | arr i j _ ih =>
    rw [Check]
    split
    · exact u.low (by assumption)
    · apply ih
      unfold fresh
      rw [Con.ren_eq_sub,Con.ren_eq_sub]
      exact u.2 _ _

end TLCA12.Offset.Pattern.Parameter.Sight
