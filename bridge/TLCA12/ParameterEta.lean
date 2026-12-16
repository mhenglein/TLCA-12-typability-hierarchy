import TLCA12.ParameterLimit

/-! Constructor eta-expansion as an ordinary syntax operation.
No equations are added to the object theory. -/
namespace TLCA12.Offset.Pattern.Parameter.Arity
open FomegaCollapse Scheme SpanTest Mismatch
variable {V W Z K : List Kind} {i j k : Kind} {r n : Nat}

def eta : (i : Kind) → {V : List Kind} → Con V i → Con V i
  | .star, _, a => a
  | .arr i j, _, f => .lam (eta j ((f.ren KRen.wk).ap (eta i (.var .top))))

theorem eta_ok {a : Con V i} (h : a.Fits r) : (eta i a).Fits r := by
  induction i generalizing V with
  | star => exact h
  | arr i j p q =>
    have e := h.order
    have d : i.order ≤ r := by simp only [Kind.order] at e; omega
    exact ⟨e,q ⟨h.ren _,p d⟩⟩

theorem eta_sub (a : Con V i) (s : KSub V W) :
    (eta i a).sub s = eta i (a.sub s) := by
  induction i generalizing V W with
  | star => rfl
  | arr i j p q => simp only [eta,Con.sub,p,q,Con.sub_wk,KSub.lift]

theorem eta_ren (a : Con V i) (s : KRen V W) :
    (eta i a).ren s = eta i (a.ren s) := by
  simp only [Con.ren_eq_sub,eta_sub]

theorem eta_conv {a b : Con V i} (u : a.Conv b) : (eta i a).Conv (eta i b) := by
  induction i generalizing V with
  | star => exact u
  | arr i j _ ih => exact .lam (ih (.ap (u.ren _) (.refl _)))

theorem eta_ap (f : Con V (.arr i j)) (a : Con V i) :
    ((eta _ f).ap a).Conv (eta j (f.ap (eta i a))) := by
  rw [eta]
  apply Con.Conv.trans (.beta _ _)
  unfold Con.openAt
  simp only [eta_sub,Con.sub,Selector.cancel,KSub.first]
  exact .refl _

theorem twice (a : Con V i) : (eta i (eta i a)).Conv (eta i a) := by
  induction i generalizing V with
  | star => exact .refl _
  | arr i j p q =>
    rw [eta,eta_ren]
    apply Con.Conv.lam
    apply Con.Conv.trans (eta_conv (eta_ap _ _))
    exact (q _).trans (eta_conv (.ap (.refl _) (p _)))

/-- Expand every variable occurrence, including locally bound ones. -/
def long : {V : List Kind} → {j : Kind} → Con V j → Con V j
  | _, j, .var x => eta j (.var x)
  | _, _, .ap a b => .ap (long a) (long b)
  | _, _, .arr a b => .arr (long a) (long b)
  | _, _, .lam a => .lam (long a)
  | _, _, .all i a => .all i (long a)

theorem long_ok {a : Con V i} (u : a.Fits r) : (long a).Fits r := by
  induction a with
  | var => exact eta_ok u
  | ap _ _ p q | arr _ _ p q => exact ⟨p u.1,q u.2⟩
  | lam _ p | all _ _ p => exact ⟨u.1,p u.2⟩

theorem long_ren (a : Con V i) (s : KRen V W) :
    (long a).ren s = long (a.ren s) := by
  induction a generalizing W <;> simp only [long,Con.ren,eta_ren, *]

end TLCA12.Offset.Pattern.Parameter.Arity
