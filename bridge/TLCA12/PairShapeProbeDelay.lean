import TLCA12.SpectrumCombine

/-! A finite family of target declarations can be pulled back through an
arbitrary action.  The second copy is delayed at one selected letter: that
letter moves it into the first copy, while all other letters run the old
action on the second copy. -/
namespace TLCA12.Offset.PairShape.Probe
open FomegaCollapse Scheme LiftSite Palette Spectrum

variable {X E : Type} {D : Alphabet X} {r : Nat} {K : List Kind}
variable [DecidableEq X]

private def localR (K : List Kind) : KRen K (K ++ K) := localRen K K
private def outerR (K : List Kind) : KRen K (K ++ K) := outerRen K K

private def leftSub (s : KSub K K) : KSub K (K ++ K) :=
  fun ⦃_⦄ x => (s x).ren (localR K)

private def moveSub : KSub K (K ++ K) := (localR K).toSub

private def rightSub (s : KSub K K) : KSub K (K ++ K) :=
  fun ⦃_⦄ x => (s x).ren (outerR K)

private def pairSub (s t : KSub K K) : KSub (K ++ K) (K ++ K) :=
  appendSub (leftSub s) (rightSub t)

private def crossSub (s : KSub K K) : KSub (K ++ K) (K ++ K) :=
  appendSub (leftSub s) moveSub

private theorem crossOuter (s : KSub K K) {j : Kind} (x : KVar K j) :
    crossSub s (outerRen K K x) = .var (localRen K K x) := by
  change appendSub (leftSub s) moveSub (outerRen K K x) = .var (localRen K K x)
  exact appendRight (leftSub s) moveSub x

private theorem pairOuter (s t : KSub K K) {j : Kind} (x : KVar K j) :
    pairSub s t (outerRen K K x) = (t x).ren (outerRen K K) := by
  change appendSub (leftSub s) (rightSub t) (outerRen K K x) = (t x).ren (outerRen K K)
  exact appendRight (leftSub s) (rightSub t) x

private theorem pairEqSum (s t : KSub K K) :
    pairSub s t = sumSub s t := by
  rfl

private theorem localAction (s : KSub K K) (t : KSub K (K ++ K))
    {j : Kind} (A : Con K j) :
    (A.ren (localR K)).sub (appendSub (leftSub s) t) = (A.sub s).ren (localR K) := by
  rw [Con.ren_sub,Con.sub_ren]
  congr 1
  funext i x
  exact appendLeft (leftSub s) t x

private theorem outerAction (s : KSub K K) (t : KSub K (K ++ K))
    {j : Kind} (A : Con K j) :
    (A.ren (outerR K)).sub (appendSub t (rightSub s)) = (A.sub s).ren (outerR K) := by
  rw [Con.ren_sub,Con.sub_ren]
  congr 1
  funext i x
  change appendSub t (rightSub s) (outerRen K K x) = (s x).ren (outerRen K K)
  exact appendRight t (rightSub s) x

private theorem outerMove (s : KSub K K) {j : Kind} (A : Con K j) :
    (A.ren (outerRen K K)).sub (crossSub s) = A.ren (localRen K K) := by
  rw [Con.ren_sub,Con.ren_eq_sub]
  congr 1
  funext i x
  change appendSub (leftSub s) moveSub (outerRen K K x) = .var (localRen K K x)
  exact appendRight (leftSub s) moveSub x

omit [DecidableEq X] in
private theorem crossFits (S : Action D r K) (c : X) :
    KSub.Fits r (crossSub (S.op c)) := by
  apply appendFits
  · intro j x hx
    exact (S.fits c x hx).ren _
  · intro j x hx
    change (Con.var (localR K x)).Fits r
    exact hx

omit [DecidableEq X] in
private theorem pairFits (S : Action D r K) (_c d : X) :
    KSub.Fits r (pairSub (S.op d) (S.op d)) := by
  apply appendFits
  · intro j x hx
    exact (S.fits d x hx).ren _
  · intro j x hx
    exact (S.fits d x hx).ren _

omit [DecidableEq X] in
private theorem crossCommute (S : Action D r K) (c d : X)
    (h : ¬ D.dep c d) :
    Commute (crossSub (S.op c)) (pairSub (S.op d) (S.op d)) := by
  intro A
  rw [Con.sub_sub,Con.sub_sub]
  apply Con.sub_congr
  intro j x
  rcases splitVar x with ⟨y,rfl⟩ | ⟨y,rfl⟩
  · simp only [crossSub,pairSub,leftSub,appendLeft]
    rw [localAction,localAction]
    have image : ((S.op c y).sub (S.op d)).Conv
        ((S.op d y).sub (S.op c)) := by
      apply probe (s := fun ⦃_⦄ x => (S.op c x).sub (S.op d))
        (t := fun ⦃_⦄ x => (S.op d x).sub (S.op c))
      intro T
      simpa only [Con.sub_sub] using S.swap c d h T
    exact image.ren (localR K)
  ·
    have left : (Con.var (localRen K K y)).sub (pairSub (S.op d) (S.op d)) =
        (S.op d y).ren (localRen K K) := by
      change appendSub (leftSub (S.op d)) (rightSub (S.op d))
          (localRen K K y) = (S.op d y).ren (localR K)
      exact appendLeft (leftSub (S.op d)) (rightSub (S.op d)) y
    rw [crossOuter,pairOuter,left,outerMove]
    exact .refl _

private def doubled (S : Action D r K) (c : X) : Action D r (K ++ K) where
  op d := if d = c then crossSub (S.op d) else pairSub (S.op d) (S.op d)
  fits d := by
    by_cases h : d = c
    · simpa only [h,ite_true] using crossFits S c
    · simpa only [h,ite_false] using pairFits S c d
  swap d e h := by
    by_cases hd : d = c
    · by_cases he : e = c
      · exfalso
        apply h
        simpa only [hd,he] using D.same c
      · subst d
        simpa only [he,ite_true,ite_false] using crossCommute S c e h
    · by_cases he : e = c
      · subst e
        have h' : ¬ D.dep c d := by
          intro dep
          exact h (D.flip dep)
        intro A
        simpa only [hd,ite_false,ite_true] using (crossCommute S c d h' A).symm
      · simp only [hd,he,ite_false]
        change Commute (pairSub (S.op d) (S.op d)) (pairSub (S.op e) (S.op e))
        rw [pairEqSum,pairEqSum]
        exact Spectrum.sumSub_commute S S d e h

private theorem leftStep (S : Action D r K) (c d : X) {j : Kind} (A : Con K j) :
    (A.ren (localR K)).sub ((doubled S c).op d) = (A.sub (S.op d)).ren (localR K) := by
  by_cases h : d = c
  · subst d
    simpa only [doubled,crossSub,leftSub,ite_true] using localAction (S.op c) moveSub A
  ·
    simpa only [doubled,pairSub,leftSub,rightSub,h,ite_false] using
      localAction (S.op d) (rightSub (S.op d)) A

private theorem crossStep (S : Action D r K) (c : X) {j : Kind} (A : Con K j) :
    (A.ren (outerR K)).sub ((doubled S c).op c) = A.ren (localR K) := by
  simpa only [doubled,crossSub,outerR,localR,ite_true] using outerMove (S.op c) A

private theorem leftRun (S : Action D r K) (c : X) (w : List X) (A : Con K .star) :
    (doubled S c).run w (A.ren (localR K)) = (S.run w A).ren (localR K) := by
  induction w generalizing A with
  | nil => rfl
  | cons d w ih =>
    rw [Action.run,leftStep,Action.run,ih]

private theorem keep (K : List Kind) (A : Con K .star) :
    A.ren (fun ⦃_⦄ x => x) = A := by
  rw [Con.ren_eq_sub]
  exact A.sub_id

private theorem oneStep (S : Action D r K) (c : X) (w : List X) :
    ∃ (L : List Kind) (T : Action D r L) (ρ : KRen K L),
      (∀ u P, T.run u (P.ren ρ) = (S.run u P).ren ρ) ∧
      ∀ (A : Con K .star), A.Fits r → ∃ B, B.Fits r ∧ T.run (c :: w) B = (S.run w A).ren ρ := by
  refine ⟨K ++ K,doubled S c,localR K,?_,?_⟩
  · exact leftRun S c
  · intro A fit
    refine ⟨A.ren (outerR K),fit.ren _,?_⟩
    rw [Action.run,crossStep,leftRun]

private theorem preimage (S : Action D r K) (w : List X) :
    ∃ (L : List Kind) (T : Action D r L) (ρ : KRen K L),
      (∀ u P, T.run u (P.ren ρ) = (S.run u P).ren ρ) ∧
      ∀ (A : Con K .star), A.Fits r → ∃ B, B.Fits r ∧ T.run w B = A.ren ρ := by
  induction w generalizing K S with
  | nil =>
    refine ⟨K,S,(fun ⦃_⦄ x => x),?_,?_⟩
    · intro u P
      rw [keep,keep]
    · intro A fit
      exact ⟨A,fit,(keep K A).symm⟩
  | cons c w ih =>
    obtain ⟨L,T,ρ,preserve,all⟩ := ih (K := K) (S := S)
    obtain ⟨M,U,τ,up,allStep⟩ := oneStep T c w
    refine ⟨M,U,(fun ⦃_⦄ x => τ (ρ x)),?_,?_⟩
    · intro u P
      have ren : P.ren (fun ⦃_⦄ x => τ (ρ x)) = (P.ren ρ).ren τ := by
        rw [Con.ren_ren]
      rw [ren,up,preserve,Con.ren_ren]
    · intro A fitA
      obtain ⟨B,fitB,eq⟩ := all A fitA
      obtain ⟨C,fitC,step⟩ := allStep B fitB
      refine ⟨C,fitC,?_⟩
      rw [step,eq,Con.ren_ren]

theorem cover (S : Action D r K) (ws : List (List X)) :
    ∃ (L : List Kind) (T : Action D r L) (ρ : KRen K L),
      (∀ w A, T.run w (A.ren ρ) = (S.run w A).ren ρ) ∧
      ∀ w ∈ ws, ∀ A : Con K .star, A.Fits r →
        ∃ B, B.Fits r ∧ T.run w B = A.ren ρ := by
  induction ws with
  | nil =>
    refine ⟨K,S,(fun ⦃_⦄ x => x),?_,?_⟩
    · intro w A
      rw [keep,keep]
    · simp
  | cons w ws ih =>
    obtain ⟨L,T,ρ,preserve,all⟩ := ih
    obtain ⟨M,U,τ,up,allStep⟩ := preimage T w
    refine ⟨M,U,(fun ⦃_⦄ x => τ (ρ x)),?_,?_⟩
    · intro w' A
      have ren : A.ren (fun ⦃_⦄ x => τ (ρ x)) = (A.ren ρ).ren τ := by
        rw [Con.ren_ren]
      rw [ren,up,preserve,Con.ren_ren]
    · intro w' hw' A fitA
      rcases List.mem_cons.mp hw' with rfl | h
      · obtain ⟨B,fitB,eq⟩ := allStep (A.ren ρ) (fitA.ren _)
        exact ⟨B,fitB,by rw [eq,Con.ren_ren]⟩
      · obtain ⟨B,fitB,eq⟩ := all w' h A fitA
        exact ⟨B.ren τ,fitB.ren _,by rw [up,eq,Con.ren_ren]⟩

end TLCA12.Offset.PairShape.Probe
