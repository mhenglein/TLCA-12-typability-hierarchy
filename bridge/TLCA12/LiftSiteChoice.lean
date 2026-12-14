import TLCA12.MismatchBlend

/-! A projection at kind j can return one of finitely many j's.
Compared with PaletteChoice this costs one extra order but gives
conversion at the actual kind, including under higher-order binders. -/
namespace TLCA12.Offset.LiftSite.Choice
open FomegaCollapse Scheme Mismatch.Selector

variable {r : Nat} {C : Type} {V W : List Kind} {j : Kind} {cs : List C}

def arity (j : Kind) : List C → Kind
  | [] => j
  | _ :: xs => .arr j (arity j xs)

theorem low (j : Kind) (xs : List C) : (arity j xs).order ≤ j.order + 1 := by
  induction xs with
  | nil => exact Nat.le_succ _
  | cons _ _ ih => simp only [arity,Kind.order]; omega

def feed : (xs : List C) → Con V (arity j xs) → (C → Con V j) → Con V j
  | [], q, _ => q
  | x :: xs, q, f => feed xs (q.ap (f x)) f

theorem feedSub (q : Con V (arity j cs)) (f : C → Con V j) (s : KSub V W) :
    (feed cs q f).sub s = feed cs (q.sub s) (fun x => (f x).sub s) := by
  induction cs with
  | nil => rfl
  | cons x xs ih => exact ih _

theorem feedFits {q : Con V (arity j cs)} {f : C → Con V j}
    (h : q.Fits r) (fit : ∀ c, (f c).Fits r) : (feed cs q f).Fits r := by
  induction cs with
  | nil => exact h
  | cons x xs ih => exact ih (q := q.ap (f x)) ⟨h,fit _⟩

private theorem feedConv {q r : Con V (arity j cs)} (h : q.Conv r) (f : C → Con V j) :
    (feed cs q f).Conv (feed cs r f) := by
  induction cs with
  | nil => exact h
  | cons x xs ih => exact ih (.ap h (.refl _))

section
variable [DecidableEq C]

/-- Accumulate the most recent matching argument. Duplicates are harmless. -/
def choose (c : C) : (xs : List C) → {V : List Kind} → Con V j → Con V (arity j xs)
  | [], _, a => a
  | x :: xs, _, a => .lam (choose c xs (if x = c then .var .top else a.ren KRen.wk))

theorem chooseFits (c : C) (xs : List C) {a : Con V j} (fit : a.Fits (j.order+1)) :
    (choose c xs a).Fits (j.order+1) := by
  induction xs generalizing V with
  | nil => exact fit
  | cons x xs ih =>
    refine ⟨low j (x :: xs),ih ?_⟩
    split
    · exact Nat.le_succ _
    · exact fit.ren _

theorem chooseSub (c : C) (xs : List C) (a : Con V j) (s : KSub V W) :
    (choose c xs a).sub s = choose c xs (a.sub s) := by
  induction xs generalizing V W with
  | nil => rfl
  | cons x xs ih =>
    simp only [choose,Con.sub,ih]
    split <;> simp only [Con.sub,KSub.lift,Con.sub_wk] <;> rfl

private theorem pick (f : C → Con V j) (c : C) (xs : List C)
    (a : Con V j) (ok : c ∈ xs ∨ a = f c) :
    (feed xs (choose c xs a) f).Conv (f c) := by
  induction xs generalizing a with
  | nil =>
    have eq := ok.resolve_left (by simp)
    subst a
    exact .refl _
  | cons x xs ih =>
    rw [feed,choose]
    apply Con.Conv.trans (feedConv (.beta _ _) f)
    rw [Con.openAt,chooseSub]
    apply ih
    by_cases hit : x = c
    · rw [ite_eq_left hit,hit]
      exact .inr rfl
    · rw [ite_eq_right hit,cancel]
      simpa [Ne.symm hit] using ok

def projection (j : Kind) (xs : List C) (c : C) (V : List Kind) := choose c xs (Con.dummy V j)

theorem select {c : C} (hc : c ∈ cs) (f : C → Con V j) (Z : List Kind)
    (ρ : KRen Z V) : (feed cs ((projection j cs c Z).ren ρ) f).Conv (f c) := by
  rw [Con.ren_eq_sub,projection,chooseSub]
  exact pick f c cs _ (.inl hc)

end
end TLCA12.Offset.LiftSite.Choice
