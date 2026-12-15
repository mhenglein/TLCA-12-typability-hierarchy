import TLCA12.ParameterEta

/-! Long terms absorb expansion of their inputs. In particular,
substituting long images simulates substitution before translation. -/
namespace TLCA12.Offset.Pattern.Parameter.Arity
open FomegaCollapse Scheme SpanTest Mismatch
variable {V W Z K : List Kind} {i j k : Kind} {r n : Nat}

variable {s t : KSub V W}

theorem long_congr (a : Con V i)
    (h : ∀ ⦃j⦄ (x : KVar V j), (eta _ (s x)).Conv (eta _ (t x))) :
    ((long a).sub s).Conv ((long a).sub t) := by
  induction a generalizing W with
  | var x => simp only [long,eta_sub,Con.sub]; exact h x
  | ap _ _ p q => exact .ap (p h) (q h)
  | arr _ _ p q => exact .arr (p h) (q h)
  | lam _ p | all _ _ p =>
    first | apply Con.Conv.lam | apply Con.Conv.all
    apply p
    intro j x
    cases x with
    | top => exact .refl _
    | old y => simpa only [eta_ren,KSub.lift] using (h y).ren KRen.wk

theorem long_fixed (a : Con V i) : (eta i (long a)).Conv (long a) := by
  induction a with
  | var x => exact twice _
  | ap f x p q =>
    exact (eta_conv (.ap (.refl _) q.symm)).trans
      ((eta_ap _ _).symm.trans (.ap p (.refl _)))
  | arr | all => exact .refl _
  | @lam V i j a p =>
    rw [long,eta]
    apply Con.Conv.lam
    apply Con.Conv.trans (eta_conv (.beta _ _))
    unfold Con.openAt
    rw [Con.ren_sub]
    apply Con.Conv.trans _ p
    apply eta_conv
    conv => rhs; rw [← Con.sub_id (long a)]
    apply long_congr
    intro l x
    cases x with
    | top => exact twice _
    | old y => exact .refl _

theorem long_sub_aux (a : Con V i)
    (h : ∀ ⦃j⦄ (x : KVar V j), (eta _ (t x)).Conv (long (s x))) :
    ((long a).sub t).Conv (long (a.sub s)) := by
  induction a generalizing W with
  | var x => rw [long,eta_sub]; exact h x
  | ap _ _ p q => exact .ap (p h) (q h)
  | arr _ _ p q => exact .arr (p h) (q h)
  | lam _ p | all _ _ p =>
    first | apply Con.Conv.lam | apply Con.Conv.all
    apply p
    intro j x
    cases x with
    | top => exact .refl _
    | old y => simpa only [long_ren,eta_ren,KSub.lift] using (h y).ren KRen.wk

theorem long_sub (a : Con V i) (s : KSub V W) :
    ((long a).sub (fun ⦃_⦄ x => long (s x))).Conv (long (a.sub s)) :=
  long_sub_aux a (fun ⦃_⦄ _ => long_fixed _)

def Ext (a b : Con V i) := (long a).Conv (long b)

theorem ext_conv {a b : Con V i} (h : a.Conv b) : Ext a b := by
  induction h with
  | refl => exact Con.Conv.refl _
  | symm _ p => exact Con.Conv.symm p
  | trans _ _ p q => exact Con.Conv.trans p q
  | ap _ _ p q => exact Con.Conv.ap p q
  | lam _ p => exact Con.Conv.lam p
  | all _ p => exact Con.Conv.all p
  | arr _ _ p q => exact Con.Conv.arr p q
  | beta a b =>
    apply Con.Conv.trans (.beta _ _)
    apply long_sub_aux
    intro j x
    cases x with
    | top => exact long_fixed _
    | old y => exact .refl _

end TLCA12.Offset.Pattern.Parameter.Arity
