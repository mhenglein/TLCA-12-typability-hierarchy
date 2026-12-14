import TLCA12.LiftSiteLocal

/-! At budget r+1 only variables of maximal order need a test.
Every constructor used as an argument has order at most r, where
we insist on actual beta conversion, even at function kinds. -/
namespace TLCA12.Offset.Spectrum
open FomegaCollapse

variable {V W : List Kind} {r : Nat} {i j k : Kind}

def Test (r : Nat) : (k : Kind) → {V : List Kind} → Con V k → Con V k → Prop
  | .star, _, a, b => a.Conv b
  | .arr i j, V, a, b =>
    if (Kind.arr i j).order ≤ r then a.Conv b
    else ∀ {W} (s : KSub V W) (x : Con W i),
      Test r j ((a.sub s).ap x) ((b.sub s).ap x)

theorem low {a b : Con V k} (h : k.order ≤ r) : Test r k a b ↔ a.Conv b := by
  cases k with
  | star => exact Iff.rfl
  | arr => simp only [Test,ite_eq_left h]

theorem high {a b : Con V (.arr i j)} (h : ¬ (Kind.arr i j).order ≤ r) :
    Test r (.arr i j) a b ↔ ∀ {W} (s : KSub V W) (x : Con W i),
      Test r j ((a.sub s).ap x) ((b.sub s).ap x) := by
  simp only [Test,ite_eq_right h]

theorem fromConv {a b : Con V k} (h : a.Conv b) : Test r k a b := by
  induction k generalizing V with
  | star => exact h
  | arr i j _ ih =>
    by_cases le : (Kind.arr i j).order ≤ r
    · exact (low le).mpr h
    · exact (high le).mpr fun s x => ih (.ap (h.sub s) (.refl x))

theorem chain {a b c : Con V k} (h : Test r k a b) (g : Test r k b c) : Test r k a c := by
  induction k generalizing V with
  | star => exact Con.Conv.trans h g
  | arr i j _ ih =>
    by_cases le : (Kind.arr i j).order ≤ r
    · rw [low le] at h g ⊢
      exact h.trans g
    · rw [high le] at h g ⊢
      exact fun s x => ih (h s x) (g s x)

theorem move {a b : Con V k} (h : Test r k a b) (s : KSub V W) :
    Test r k (a.sub s) (b.sub s) := by
  cases k with
  | star => exact Con.Conv.sub h s
  | arr i j =>
    by_cases le : (Kind.arr i j).order ≤ r
    · rw [low le] at h ⊢
      exact h.sub s
    · rw [high le] at h ⊢
      intro Z t x
      rw [Con.sub_sub,Con.sub_sub]
      exact h _ x

theorem abstractTest {a b : Con (i :: V) j} (h : Test r j a b) :
    Test r (.arr i j) (.lam a) (.lam b) := by
  by_cases le : (Kind.arr i j).order ≤ r
  · have hj : j.order ≤ r := by simp only [Kind.order] at le; omega
    exact fromConv (.lam ((low hj).mp h))
  · rw [high le]
    intro W s x
    exact chain (fromConv (.beta _ _))
      (chain (move (move h (s.lift i)) (KSub.first x)) (fromConv (.symm (.beta _ _))))

theorem appTest {f g : Con V (.arr i j)} (h : Test r (.arr i j) f g) (x : Con V i) :
    Test r j (f.ap x) (g.ap x) := by
  by_cases le : (Kind.arr i j).order ≤ r
  · exact fromConv (.ap ((low le).mp h) (.refl x))
  · simpa only [Con.sub_id] using (high le).mp h KSub.identity x

/-- No extensionality principle is used to transport an argument. -/
theorem properSub {a : Con V k} (ha : a.Fits (r+1)) {s t : KSub V W}
    (same : ∀ ⦃j⦄ (x : KVar V j), j.order ≤ r+1 → Test r j (s x) (t x)) :
    Test r k (a.sub s) (a.sub t) := by
  induction a generalizing W with
  | var x => exact same x ha
  | @ap _ i j f x hf hx =>
    have bound := Con.Fits.order (a := f) ha.1
    have hi : i.order ≤ r := by simp only [Kind.order] at bound; omega
    have e := appTest (hf ha.1 same) (x.sub s)
    exact chain e (fromConv (.ap (.refl _) ((low hi).mp (hx ha.2 same))))
  | arr a b ha' hb' => exact Con.Conv.arr (ha' ha.1 same) (hb' ha.2 same)
  | lam a ih =>
    apply abstractTest
    apply ih ha.2
    intro l x low
    cases x with
    | top => exact fromConv (.refl _)
    | old x =>
      simp only [KSub.lift,Con.ren_eq_sub]
      exact move (same x low) _
  | all j a ih =>
    apply Con.Conv.all
    apply ih ha.2
    intro l x low
    cases x with
    | top => exact fromConv (.refl _)
    | old x =>
      simp only [KSub.lift,Con.ren_eq_sub]
      exact move (same x low) _

end TLCA12.Offset.Spectrum
