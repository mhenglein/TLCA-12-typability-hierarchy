import TLCA12.ParameterSight

/-! The comparison is sufficient for every proper expression. The
source order bounds the argument order even below binders. -/
namespace TLCA12.Offset.Pattern.Parameter.Sight
open TLCA12.Cost FomegaCollapse Spine Scheme SpanTest Mismatch Mismatch.Selector
variable {V W Z K : List Kind} {i j k : Kind}
variable {a b h jn n m p q r u L : Nat}

def Same (r : Nat) (s t : KSub V W) :=
  ∀ ⦃k⦄ (x : KVar V k), k.order ≤ r → Agree r k (s x) (t x)

def Observe (r : Nat) (s t : KSub V W) :=
  ∀ A : Ty V, A.Fits r → (A.sub s).Conv (A.sub t)

variable {s t : KSub V W}

theorem Same.lift (e : Same r s t) (i : Kind) : Same r (s.lift i) (t.lift i) := by
  intro k x l
  cases x with
  | top => exact Agree.exactness (.refl _)
  | old x =>
    simp only [KSub.lift,Con.ren_eq_sub]
    exact (e x l).sub _

theorem Same.all (e : Same r s t) {a : Con V k} (o : a.Fits r) :
    Agree r k (a.sub s) (a.sub t) := by
  induction a generalizing W with
  | var x => exact e x o
  | @ap _ i j f x hf hx =>
    have hi : i.order < r := (Nat.max_le.mp (Con.Fits.order (a := f) o.1)).1
    exact ((hf e o.1).ap _).trans (Agree.exactness (.ap (.refl _) ((hx e o.2).low hi)))
  | arr a b u v => exact Con.Conv.arr (u e o.1) (v e o.2)
  | lam a ih => exact Agree.lam (ih (e.lift _) o.2)
  | all i a ih => exact Con.Conv.all (ih (e.lift i) o.2)

theorem Same.observe (e : Same r s t) : Observe r s t :=
  fun _ o => e.all o

end TLCA12.Offset.Pattern.Parameter.Sight
