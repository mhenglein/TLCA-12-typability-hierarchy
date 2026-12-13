import TLCA12.PaletteClose
import TLCA12.PaletteChoice

/-! Combine the finite selector with calls under unrelated type binders.
One pair of types suffices, including when a call both receives a value
and supplies another. -/
namespace TLCA12.Offset.Palette
open FomegaCollapse Scheme Mismatch.Selector

variable {C X : Type} {D : Alphabet X} {L K W : List Kind}
  {xs : List C} {r : Nat} {P Q : Con W .star} {m : Tm}

/-- Parameters of kind above one cannot occur in a fitting source. -/
def mergeSub (q : Con K (arity xs)) (f : C → KSub W L) : KSub W (L ++ K) :=
  fun ⦃j⦄ x => if j.order ≤ 1 then
    mix xs j (q.ren (outerRen L K)) (fun c => (f c x).ren (localRen L K))
    else Con.dummy _ j

theorem mergeFits {q : Con K (arity xs)} {f : C → KSub W L}
    (hr : 1 ≤ r) (hq : q.Fits r) (hf : ∀ c, KSub.Fits 1 (f c)) :
    KSub.Fits r (mergeSub q f) := by
  intro j x hj
  unfold mergeSub
  split
  next h => exact mixFits (hq.ren _) (fun c => ((hf c x h).mono hr).ren _) hj
  next => exact Con.dummy_fits _ hj

theorem atChoice [DecidableEq C] {q : Con K (arity xs)} {c : C}
    (hc : c ∈ xs) (f : C → KSub W L) {s : KSub K K}
    (choice : q.sub s = projection xs c K) (hp : P.Fits 1) :
    ((bind K L (P.sub (mergeSub q f))).sub s).Conv
      ((close (P.sub (f c))).ren (fromEmpty K)) := by
  apply specialize
  rw [Con.sub_sub,Con.sub_ren]
  apply properSub hp
  intro j x low
  simp only [mergeSub,ite_eq_left low,mixSub,outerSub,localSub,choice,projectionRen]
  exact chooseTest hc (fun y => (f y x).ren (localRen L K))

/-- The output goes to the recovered result and the recovered input
goes to the domain. These are variable judgements, not type equalities. -/
theorem family [DecidableEq C] (i : C → Instance W)
    (hr : 1 ≤ r) (hp : P.Fits 1) (h : Ranked 1 [P] m Q)
    (all : ∀ c, c ∈ xs) (word : C → List X)
    (S : Action D r K) {q : Con K (arity xs)} (hq : q.Fits r)
    (sel : ∀ c, q.sub (S.seq (word c)) = projection xs c K) :
    ∃ B A : Con K .star, B.Fits r ∧ Ranked r [B] m A ∧
      ∀ c, Ranked r [S.run (word c) A] (.var 0) (((i c).ty Q).ren (fromEmpty K)) ∧
           Ranked r [((i c).ty P).ren (fromEmpty K)] (.var 0) (S.run (word c) B) := by
  obtain ⟨L,b,⟨e⟩⟩ := Padding.common (fun c => (i c).ctx) (fun c => (i c).bounded) xs all
  let f := fun c => (i c).extend (e c)
  have ok := mergeFits (f := f) hr hq (fun c => (i c).fitsExtend (e c))
  have br : Bounded r L := fun j hj => Nat.le_trans (b j hj) hr
  have bp := (hp.mono hr).sub ok
  have ab := bindTyping br bp ((h.mono hr).sub _ ok)
  refine ⟨_,_,bindFits br bp,ab,fun c => ?_⟩
  have p := ((i c).both (e c) b hp).1
  have a := ((i c).both (e c) b h.fits).2
  have ca := atChoice (all c) f (sel c) h.fits
  have cp := atChoice (all c) f (sel c) hp
  rw [← S.seq_eq,← S.seq_eq]
  constructor
  · have fq := (h.fits.sub ((i c).fitsExtend (e c)))
    have fit := ((close_fits b fq).mono hr).ren (fromEmpty K)
    exact changeInput (.conv (.var rfl (ab.fits.sub (S.bound _))) ca fit)
      ((a.mono hr).ren _)
  · exact .conv ((p.mono hr).ren _) cp.symm ((bindFits br bp).sub (S.bound _))

end TLCA12.Offset.Palette
