import TLCA12.CostView

/-!
The three calls in a single copy of Peng's witness yield either a seed
or a squaring step at the origin coming from the previous copy. Their
raw substitution costs are additive, independently of the ambient order.
-/
namespace TLCA12.Cost
open FomegaCollapse Spine

variable {V W Z : List Kind} {j : Kind} {r H q d n i : Nat} {Γ Δ : OCtx V}
  {A B C : Con V .star} {P : Con W .star} {t f x : Tm} {σ : KSub V Z}
open Tm

theorem Proof.under (h : Proof r H q Γ (.lam t) (.arr A B)) :
    ∃ U, A.Conv U ∧ Proof r (grow q H) q (U :: Γ) t B := by
  cases h.view with
  | arrow eq _ body => exact ⟨_,eq.arr_inj.1,.conv body eq.arr_inj.2.symm h.ranked.fits.2⟩
  | quant eq => exact False.elim eq.arr_all

theorem Proof.argument (h : Proof r H q Γ (.ap (.var i) x) A)
    (e : Γ[i]? = some B) (o : Origin r P d B) (fit : P.Fits r) :
    ∃ s : KSub W V, KSub.Fits r s ∧ Shallow (d+q*grow q H) s ∧
      Ranked r Γ x (P.sub s) := by
  obtain ⟨U,T,hf,hx,_⟩ := h.application
  cases hf.lookupOrigin e o with
  | arrow s eq hs cost origin =>
    exact ⟨s,hs,cost,.conv hx.ranked (eq.arr_inj.1.trans origin) (fit.sub hs)⟩
  | quant eq => exact False.elim eq.arr_all

private def pick (n : Nat) : Nat → Nat
  | 0 => 1
  | _+1 => n+2

private theorem alone {U T : Con V .star}
    (h : Ranked r (U :: T :: Γ) (t.ren (pick Γ.length)) A) : Ranked r [T] t A := by
  apply Ranked.unrename _ h
  intro i X e
  cases i with
  | zero => exact e
  | succ i => simp [pick] at e

/-- Seven fixed passes suffice for the three lambdas and three calls.
The third lambda uses two passes to discard its result prefix. -/
def payload (q H : Nat) := Nat.repeat (grow q) 7 H

def originCost (q H : Nat) := q*H

def stepCost (q H : Nat) := originCost q H + q * grow q (payload q H)

structure Link (r j q H : Nat) (A B : Con V .star) (Z : List Kind) where
  input : Con Z .star
  finishType : Con Z .star
  fits : input.Fits r
  source : Origin r input 0 B
  budget : height finishType ≤ payload q H
  seedAt : ∀ {W : List Kind} {P : Con W .star}, P.Fits r → Origin r P (originCost q H) A →
    ∃ s : KSub W Z, KSub.Fits r s ∧ Shallow (stepCost q H) s ∧
      Ranked r [] (seed j) (P.sub s)
  move : ∀ {W : List Kind} {P : Con W .star}, P.Fits r → Origin r P (originCost q H) A →
    ∃ s : KSub W Z, KSub.Fits r s ∧ Shallow (stepCost q H) s ∧
      Ranked r [input] (square (.var 0)) (P.sub s)
  finish : Ranked r [input] (Tm.tail j (.var 0)) finishType

theorem link {j : Nat} (h : Proof r H q Γ (witness j) (.arr A B)) :
    ∃ Z, Nonempty (Link r j q H A B Z) := by
  unfold witness at h
  obtain ⟨U,e,outer⟩ := h.under
  obtain ⟨Z,ρ,T,R,ht,orig,body⟩ := outer.view.fresh
  obtain ⟨D,_,main⟩ := body.view.forget
  obtain ⟨C,_,two,last,hC⟩ := main.application
  obtain ⟨_,_,one,left,_⟩ := two.application
  obtain ⟨_,_,_,right,_⟩ := one.application
  have wide (x : Nat) : x ≤ grow q (grow q x) := Nat.le_trans base_le base_le
  refine ⟨Z,⟨T,C,ht,orig,Nat.le_trans hC (wide _),?_,?_,?_⟩⟩
  · intro W P fit prev
    obtain ⟨s,k,l,hs⟩ := right.argument (i := 2) rfl ((prev.change e).ren ρ) fit
    refine ⟨s,k,l,?_⟩
    let Δ := D :: T :: (U :: Γ).map (Con.ren ρ)
    apply Ranked.unrename (Γ := Δ) (fun _ => Δ.length)
    · rw [seed_ren]
      exact hs
    · intro i X hi
      simp at hi
  · intro W P fit prev
    have take := left.weaken (d := payload q H) base_le (Nat.le_refl _)
    obtain ⟨s,k,l,hm⟩ := take.argument (i := 2) rfl ((prev.change e).ren ρ) fit
    exact ⟨s,k,l,alone (U := D) (Γ := (U :: Γ).map (Con.ren ρ)) hm⟩
  · apply alone (U := D) (Γ := (U :: Γ).map (Con.ren ρ))
    rw [tail_ren]
    exact last.ranked

end TLCA12.Cost
