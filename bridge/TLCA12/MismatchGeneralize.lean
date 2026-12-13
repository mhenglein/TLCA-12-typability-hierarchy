import TLCA12.MismatchDouble

/-! The inner call in f (f z) can be generalized before becoming
an argument. Carry a whole pair of templates under that binder. -/
namespace TLCA12.Offset.Mismatch
open FomegaCollapse

variable {K : List Kind} {j k : Kind} {r : Nat} {m : Tm}

/-- With the first selector the result supplies T. With the second
selector the input may be supplied by R. -/
def Link (r : Nat) (m : Tm) (L H : Con K j) (T R : Con K .star) :=
  ∃ A B : Con (j :: K) .star, B.Fits r ∧ Ranked r [B] m A ∧
    Ranked r [A.openAt L] (.var 0) T ∧ Ranked r [R] (.var 0) (B.openAt H)

private theorem bindOne {A B : Con (k :: K) .star}
    (fit : B.Fits r) (h : Ranked r [B] m A) (hk : k.order ≤ r) :
    Ranked r [.all k B] m (.all k A) := by
  apply Ranked.gen _ hk
  refine changeInput ?_ h
  have step := Ranked.inst (.var .top)
    (Ranked.var (Γ := [(.all k B : Con K .star).ren (KRen.wk (j := k))])
      (i := 0) rfl (Con.Fits.ren (a := Con.all k B) ⟨hk,fit⟩ _)) hk
  have eq : (B.ren (KRen.lift KRen.wk k)).openAt (.var .top) = B := by
    rw [Con.openAt,Con.ren_sub]
    refine Eq.trans ?_ (Con.sub_id B)
    congr 1
    funext i x
    cases x <;> rfl
  change Ranked r _ _ ((B.ren (KRen.lift KRen.wk k)).openAt (.var .top)) at step
  rwa [eq] at step

private def flip : KRen (j :: k :: K) (k :: j :: K)
  | _, .top => .old .top
  | _, .old .top => .top
  | _, .old (.old x) => .old (.old x)

private theorem flip_open (A : Con (j :: k :: K) .star) (L : Con K j) :
    (Con.all k (A.ren flip)).openAt L = .all k (A.openAt (L.ren KRen.wk)) := by
  simp only [Con.openAt,Con.sub,Con.ren_sub]
  congr 2
  funext i x
  cases x with
  | top => rfl
  | old x => cases x <;> rfl

theorem Link.gen {L H : Con K j} {R : Con K .star} {T : Con (k :: K) .star}
    (h : Link r m (L.ren KRen.wk) (H.ren KRen.wk) T (R.ren KRen.wk))
    (hl : L.Fits r) (hk : k.order ≤ r) : Link r m L H (.all k T) R := by
  obtain ⟨A,B,b,body,out,input⟩ := h
  refine ⟨.all k (A.ren flip),.all k (B.ren flip),⟨hk,b.ren _⟩,
    bindOne (b.ren _) (body.ren flip) hk,?_,?_⟩
  · rw [flip_open]
    exact bindOne (body.fits.sub (KSub.Fits.first (hl.ren _))) out hk
  · rw [flip_open]
    exact .gen input hk

end TLCA12.Offset.Mismatch
