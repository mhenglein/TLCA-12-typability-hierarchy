import TLCA12.MismatchBlend

/-! One finite choice at order one is enough to interpolate a whole
family of substitutions. As in the two-branch argument of #274, the
conclusion concerns proper types. There is no eta conversion rule. -/
namespace TLCA12.Offset.Palette
open FomegaCollapse Scheme Mismatch.Selector

variable {r : Nat} {C : Type} {V W : List Kind} {j : Kind} {cs : List C}

def arity : List C → Kind
  | [] => .star
  | _ :: xs => .arr .star (arity xs)

theorem low (xs : List C) : (arity xs).order ≤ 1 := by
  induction xs with
  | nil => exact Nat.zero_le _
  | cons _ _ ih => simp only [arity,Kind.order]; omega

def feed : (xs : List C) → Con V (arity xs) → (C → Con V .star) → Con V .star
  | [], q, _ => q
  | x :: xs, q, f => feed xs (q.ap (f x)) f

theorem feedSub (q : Con V (arity cs)) (f : C → Con V .star) (s : KSub V W) :
    (feed cs q f).sub s = feed cs (q.sub s) (fun x => (f x).sub s) := by
  induction cs with
  | nil => rfl
  | cons x xs ih => exact ih _

theorem feedFits {q : Con V (arity cs)} {f : C → Con V .star}
    (h : q.Fits r) (fit : ∀ c, (f c).Fits r) : (feed cs q f).Fits r := by
  induction cs with
  | nil => exact h
  | cons x xs ih => exact ih (q := q.ap (f x)) ⟨h,fit _⟩

private theorem feedConv {q r : Con V (arity cs)} (h : q.Conv r) (f : C → Con V .star) :
    (feed cs q f).Conv (feed cs r f) := by
  induction cs with
  | nil => exact h
  | cons x xs ih => exact ih (.ap h (.refl _))

section
variable [DecidableEq C]

/-- Accumulate the most recent matching argument. Duplicates are harmless. -/
def choose (c : C) : (xs : List C) → {V : List Kind} → Con V .star → Con V (arity xs)
  | [], _, a => a
  | x :: xs, _, a => .lam (choose c xs (if x = c then .var .top else a.ren KRen.wk))

theorem chooseFits (c : C) (xs : List C) {a : Con V .star} (fit : a.Fits 1) :
    (choose c xs a).Fits 1 := by
  induction xs generalizing V with
  | nil => exact fit
  | cons x xs ih =>
    refine ⟨low (x :: xs),ih ?_⟩
    split
    · exact Nat.zero_le _
    · exact fit.ren _

theorem chooseSub (c : C) (xs : List C) (a : Con V .star) (s : KSub V W) :
    (choose c xs a).sub s = choose c xs (a.sub s) := by
  induction xs generalizing V W with
  | nil => rfl
  | cons x xs ih =>
    simp only [choose,Con.sub,ih]
    split <;> simp only [Con.sub,KSub.lift,Con.sub_wk] <;> rfl

private theorem pick (f : C → Con V .star) (c : C) (xs : List C)
    (a : Con V .star) (ok : c ∈ xs ∨ a = f c) :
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

def projection (xs : List C) (c : C) (V : List Kind) := choose c xs (bot V)

theorem projectionSub (c : C) (s : KSub V W) :
    (projection cs c V).sub s = projection cs c W := chooseSub c cs _ s

theorem projectionRen (c : C) (ρ : KRen V W) :
    (projection cs c V).ren ρ = projection cs c W := by
  rw [Con.ren_eq_sub,projectionSub]

end

def mix (xs : List C) : (j : Kind) → {V : List Kind} →
    Con V (arity xs) → (C → Con V j) → Con V j
  | .star, _, q, f => feed xs q f
  | .arr _ k, _, q, f =>
    .lam (mix xs k (q.ren KRen.wk) (fun c => ((f c).ren KRen.wk).ap (.var .top)))

theorem mixFits {q : Con V (arity cs)} {f : C → Con V j}
    (h : q.Fits r) (fit : ∀ c, (f c).Fits r) (hj : j.order ≤ r) :
    (mix cs j q f).Fits r := by
  induction j generalizing V with
  | star => exact feedFits h fit
  | arr i j _ ih =>
    have hI : i.order ≤ r := by simp only [Kind.order] at hj; omega
    have hJ : j.order ≤ r := by simp only [Kind.order] at hj; omega
    exact ⟨hj,ih (h.ren _) (fun c => ⟨(fit c).ren _,hI⟩) hJ⟩

theorem mixSub (q : Con V (arity cs)) (f : C → Con V j) (s : KSub V W) :
    (mix cs j q f).sub s = mix cs j (q.sub s) (fun c => (f c).sub s) := by
  induction j generalizing V W with
  | star => exact feedSub _ _ _
  | arr _ _ _ ih => simp only [mix,Con.sub,ih,Con.sub_wk,KSub.lift]

theorem chooseTest [DecidableEq C] {c : C} (hc : c ∈ cs) (f : C → Con V j) :
    Test j (mix cs j (projection cs c V) f) (f c) := by
  induction j generalizing V with
  | star => exact pick f c cs _ (.inl hc)
  | arr i j _ ih =>
    intro W s x
    rw [mixSub,projectionSub]
    refine chain (fromConv (.beta _ _)) ?_
    unfold Con.openAt
    rw [mixSub]
    simp only [projectionRen,projectionSub,Con.sub,cancel,KSub.first]
    exact ih (fun z => ((f z).sub s).ap x)

end TLCA12.Offset.Palette
