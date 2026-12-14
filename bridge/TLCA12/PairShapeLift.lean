import TLCA12.SpectrumCriterion

/-! A finite family of copies carries any transition with a fitting
substitution attached to each move. Leave variables outside the
chosen copies fixed, so commutation holds on the entire context. -/
namespace TLCA12.Offset.PairShape
open FomegaCollapse Scheme LiftSite Network

variable {K L : List Kind} {r : Nat} {Q : Type} {j : Kind}

def Used (p : Copies r Q K L) (x : KVar L j) :=
  ∃ (q : Q) (y : KVar K j), p.put q y = x

structure Move (p : Copies r Q K L) (next : Q → Q) (f : Q → KSub K K) (s : KSub L L) : Prop where
  fit : KSub.Fits r s
  active : ∀ q ⦃i⦄ (x : KVar K i), s (p.put q x) = (f q x).ren (p.put (next q))
  idle : ∀ ⦃i⦄ (x : KVar L i), ¬ Used p x → s x = .var x

theorem liftMove (p : Copies r Q K L) (next : Q → Q) (f : Q → KSub K K)
    (hf : ∀ q, KSub.Fits r (f q)) : ∃ s, Move p next f s := by
  classical
  let g : Q → KSub K L := fun q ⦃_⦄ x => (f q x).ren (p.put (next q))
  obtain ⟨s,hs,read⟩ := p.split g (fun q ⦃_⦄ x h => (hf q x h).ren _)
  refine ⟨fun ⦃_⦄ x => if Used p x then s x else .var x,?_,?_,?_⟩
  · intro i x h
    change (if Used p x then s x else Con.var x).Fits r
    split
    · exact hs x h
    · exact h
  · intro q i x
    rw [ite_eq_left (show Used p (p.put q x) from ⟨q,x,rfl⟩)]
    exact read q x
  · exact fun ⦃_⦄ x no => ite_eq_right no

namespace Move

variable {p : Copies r Q K L} {a b : Q → Q} {f g : Q → KSub K K} {s t : KSub L L}

theorem step (m : Move p a f s) (q : Q) (A : Con K j) :
    (A.ren (p.put q)).sub s = (A.sub (f q)).ren (p.put (a q)) := by
  rw [Con.ren_sub,Con.sub_ren]
  congr 1
  funext i x
  exact m.active q x

theorem square (m : Move p a f s) (n : Move p b g t)
    (next : ∀ q, b (a q) = a (b q))
    (op : ∀ q (A : Con K .star),
      ((A.sub (f q)).sub (g (a q))).Conv ((A.sub (g q)).sub (f (b q)))) :
    Commute s t := by
  intro A
  rw [Con.sub_sub,Con.sub_sub]
  apply Con.sub_congr
  intro i x
  by_cases h : Used p x
  · obtain ⟨q,y,rfl⟩ := h
    simp only [m.active,n.active,n.step,m.step,next]
    have eq : ∀ T : Con K .star,
        (T.sub (fun ⦃_⦄ z => (f q z).sub (g (a q)))).Conv
          (T.sub (fun ⦃_⦄ z => (g q z).sub (f (b q)))) := by
      intro T
      simpa only [Con.sub_sub] using op q T
    exact (probe eq y).ren _
  · simp only [m.idle x h,n.idle x h,Con.sub]
    exact .refl _

end Move

end TLCA12.Offset.PairShape
