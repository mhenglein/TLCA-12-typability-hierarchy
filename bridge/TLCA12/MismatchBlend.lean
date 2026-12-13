import TLCA12.MismatchRecover

/-!
Pointwise selection for first-order proper types. Adapted from the
independent Proper.lean proof for #274. The auxiliary relation tests
function kinds on arguments. It adds no constructor conversion rule.
-/
namespace TLCA12.Offset.Mismatch.Selector
open FomegaCollapse
variable {V W Z : List Kind} {i j k : Kind}

def Test : (k : Kind) → {V : List Kind} → Con V k → Con V k → Prop
  | .star, _, a, b => a.Conv b
  | .arr i j, V, a, b => ∀ {W} (s : KSub V W) (x : Con W i),
      Test j ((a.sub s).ap x) ((b.sub s).ap x)

theorem fromConv {a b : Con V k} (h : a.Conv b) : Test k a b := by
  induction k generalizing V with
  | star => exact h
  | arr i j _ ih =>
    intro W s x
    exact ih (.ap (h.sub s) (.refl x))

theorem chain {a b c : Con V k} (h : Test k a b) (g : Test k b c) : Test k a c := by
  induction k generalizing V with
  | star => exact Con.Conv.trans h g
  | arr i j _ ih =>
    intro W s x
    exact ih (h s x) (g s x)

theorem move {a b : Con V k} (h : Test k a b) (s : KSub V W) :
    Test k (a.sub s) (b.sub s) := by
  cases k with
  | star => exact Con.Conv.sub h s
  | arr i j =>
    intro Z t x
    rw [Con.sub_sub,Con.sub_sub]
    exact h _ x

theorem abstractTest {a b : Con (i :: V) j} (h : Test j a b) :
    Test (.arr i j) (.lam a) (.lam b) := by
  intro W s x
  exact chain (fromConv (.beta _ _))
    (chain (move (move h (s.lift i)) (KSub.first x)) (fromConv (.symm (.beta _ _))))

/-- In a term fitting one, the argument in each constructor
application is proper. This includes applications under binders. -/
theorem properSub {a : Con V k} (ha : a.Fits 1) {s t : KSub V W}
    (same : ∀ ⦃j⦄ (x : KVar V j), j.order ≤ 1 → Test j (s x) (t x)) :
    Test k (a.sub s) (a.sub t) := by
  induction a generalizing W with
  | var x => exact same x ha
  | @ap _ i j f x hf hx =>
    have bound := Con.Fits.order (a := f) ha.1
    have hi : i = .star := by
      cases i with
      | star => rfl
      | arr => simp only [Kind.order] at bound; omega
    subst i
    have e := hf ha.1 same KSub.identity (x.sub s)
    simp only [Con.sub_id] at e
    exact chain e (fromConv (.ap (.refl _) (hx ha.2 same)))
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

def pointwise : (k : Kind) → {V : List Kind} → Con V Flag → Con V k → Con V k → Con V k
  | .star, _, q, a, b => (q.ap a).ap b
  | .arr _ j, _, q, a, b => .lam (pointwise j (q.ren KRen.wk)
      ((a.ren KRen.wk).ap (.var .top)) ((b.ren KRen.wk).ap (.var .top)))

theorem fitsPair {q : Con V Flag} {a b : Con V k}
    (hq : q.Fits 1) (ha : a.Fits 1) (hb : b.Fits 1) :
    (pointwise k q a b).Fits 1 := by
  induction k generalizing V with
  | star => exact ⟨⟨hq,ha⟩,hb⟩
  | arr i j _ ih =>
    have h := ha.order
    have hi : i.order ≤ 1 := by simp only [Kind.order] at h; omega
    exact ⟨h,ih (hq.ren _) ⟨ha.ren _,hi⟩ ⟨hb.ren _,hi⟩⟩

theorem pairSub (q : Con V Flag) (a b : Con V k) (s : KSub V W) :
    (pointwise k q a b).sub s = pointwise k (q.sub s) (a.sub s) (b.sub s) := by
  induction k generalizing V W with
  | star => rfl
  | arr i j _ ih =>
    simp only [pointwise,Con.sub,ih,Con.sub_wk,KSub.lift]

theorem fstC (a b : Con V .star) : ((left V).ap a |>.ap b).Conv a := by
  apply Con.Conv.trans (.ap (.beta _ _) (.refl _))
  have h := Con.Conv.beta (a.ren (KRen.wk (j := .star))) b
  rw [Con.open_wk] at h
  exact h

theorem sndC (a b : Con V .star) : ((right V).ap a |>.ap b).Conv b := by
  exact .trans (.ap (.beta _ _) (.refl _)) (.beta _ _)

theorem cancel (a : Con V k) (x : Con V i) :
    (a.ren KRen.wk).sub (KSub.first x) = a := Con.open_wk a x

theorem laws (a b : Con V k) :
    Test k (pointwise k (left V) a b) a ∧ Test k (pointwise k (right V) a b) b := by
  induction k generalizing V with
  | star => exact ⟨fstC a b,sndC a b⟩
  | arr i j _ ih =>
    constructor
    · intro W s x
      rw [pairSub]
      refine chain (fromConv (.beta _ _)) ?_
      unfold Con.openAt
      rw [pairSub]
      simp only [Con.sub,cancel,KSub.first]
      exact (ih ((a.sub s).ap x) ((b.sub s).ap x)).1
    · intro W s x
      rw [pairSub]
      refine chain (fromConv (.beta _ _)) ?_
      unfold Con.openAt
      rw [pairSub]
      simp only [Con.sub,cancel,KSub.first]
      exact (ih ((a.sub s).ap x) ((b.sub s).ap x)).2

def together (s t : KSub V W) : KSub V (Flag :: W) :=
  fun ⦃k⦄ x => pointwise k (.var .top) ((s x).ren KRen.wk) ((t x).ren KRen.wk)

/-- The same parameter realizes both substitutions simultaneously
on every proper first-order type, including non-normal syntax. -/
theorem blendTypes (a : Con V .star) (ha : a.Fits 1) (s t : KSub V W) :
    ((a.sub (together s t)).openAt (left W)).Conv (a.sub s) ∧
    ((a.sub (together s t)).openAt (right W)).Conv (a.sub t) := by
  simp only [Con.openAt, Con.sub_sub]
  constructor
  · apply properSub ha
    intro j x _
    simp only [together,pairSub,cancel]
    exact (laws (s x) (t x)).1
  · apply properSub ha
    intro j x _
    simp only [together,pairSub,cancel]
    exact (laws (s x) (t x)).2

theorem links {P Q : Con V .star} {m : Tm}
    (p : P.Fits 1) (g : Ranked 1 [P] m Q) : Pairs m P Q := by
  intro K s t hs ht
  have h : KSub.Fits 1 (together s t) := by
    intro j x hx
    exact fitsPair (show (Con.var (.top : KVar (Flag :: K) Flag)).Fits 1 from Nat.le_refl 1)
      ((hs x hx).ren _) ((ht x hx).ren _)
  have pp := p.sub h
  have qq := g.fits.sub h
  refine ⟨_,_,pp,g.sub _ h,?_,?_⟩
  · exact .conv (.var rfl (qq.sub (KSub.Fits.first (leftFit K))))
      (blendTypes Q g.fits s t).1 (g.fits.sub hs)
  · exact .conv (.var rfl (p.sub ht)) (blendTypes P p s t).2.symm
      (pp.sub (KSub.Fits.first (rightFit K)))

end TLCA12.Offset.Mismatch.Selector
