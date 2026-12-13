import TLCA12.MismatchFlag
import TLCA12.MismatchGeneralize
import TLCA12.MismatchRange

/-! Recover a one-parameter typing from the two calls. The outer
use fixes a substitution on the domain. The inner call can end in
an arbitrary combination of quantifier and conversion rules. -/
namespace TLCA12.Offset.Mismatch
open FomegaCollapse Scheme

variable {K W : List Kind} {P Q : Con W .star} {m : Tm}
  {i : Nat} {Γ : OCtx K} {B T : Con K .star} {x : Tm}

def Pairs (m : Tm) (P Q : Con W .star) :=
  ∀ {K} {s t : KSub W K}, KSub.Fits 1 s → KSub.Fits 1 t →
    Link 1 m (left K) (right K) (Q.sub s) (P.sub t)

/-- Quantifiers can intervene between the argument and function uses. -/
theorem inner (mix : Pairs m P Q) (h : Ranked 1 Γ (.ap (.var i) x) T)
    (look : Γ[i]? = some B) (rng : Range 1 Q B)
    {t : KSub W K} (ht : KSub.Fits 1 t) :
    Link 1 m (left K) (right K) T (P.sub t) := by
  generalize eq : Tm.ap (.var i) x = y at h
  induction h with
  | var | lam => contradiction
  | ap f _ =>
    cases eq
    cases range_var f look rng with
    | all e => exact False.elim e.arr_all
    | arr e s hs eb =>
      obtain ⟨U,V,v,g,a,b⟩ := mix hs ht
      exact ⟨U,V,v,g,.conv a (e.arr_inj.2.trans eb).symm f.fits.2,b⟩
  | inst c _ hc ih =>
    obtain ⟨U,V,v,g,a,b⟩ := ih look rng ht eq
    exact ⟨U,V,v,g,.inst c a hc,b⟩
  | conv _ e fit ih =>
    obtain ⟨U,V,v,g,a,b⟩ := ih look rng ht eq
    exact ⟨U,V,v,g,.conv a e fit,b⟩
  | @gen Y Δ _ k A _ hk ih =>
    let u : KSub W (k :: Y) := fun ⦃_⦄ z => (t z).ren KRen.wk
    have hu : KSub.Fits 1 u := fun ⦃_⦄ z hz => (ht z hz).ren _
    have next := ih (by simp [OCtx.wk,look]) (rng.ren KRen.wk) hu eq
    apply Link.gen _ (leftFit Y) hk
    rw [Con.sub_ren]
    exact next

/-- A selector whose two specializations are connected by a variable use. -/
def Selected (m : Tm) :=
  ∃ A B : Con [Flag] .star, B.Fits 1 ∧ Ranked 1 [B] m A ∧
    Ranked 1 [A.openAt (left [])] (.var 0) (B.openAt (right []))

theorem recover (h : Ordinary 1 0 (twice m))
    (mix : ∀ {W} {P Q : Con W .star}, P.Fits 1 → Ranked 1 [P] m Q → Pairs m P Q) :
    Selected m := by
  obtain ⟨_,typed⟩ := inputs h
  obtain ⟨_,_,d,f⟩ := typed.inv_ap
  obtain ⟨_,_,call⟩ := d.inv_lam.body.forget
  obtain ⟨W,ρ,P,Q,p,dom,rng,g⟩ := templates f.body
  obtain ⟨t,ht,arg⟩ := call.arg (i := 1) rfl dom p
  obtain ⟨A,B,b,body,give,take⟩ := inner (mix p g) arg rfl rng ht
  exact ⟨A,B,b,body,useAt take give⟩

end TLCA12.Offset.Mismatch
