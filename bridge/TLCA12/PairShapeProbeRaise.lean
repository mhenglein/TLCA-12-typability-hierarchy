import TLCA12.PairShapeProbeReject

/-! An action can be used at a greater order by fixing all higher
parameters. This preserves the results of every word on old types. -/
namespace TLCA12.Offset.PairShape.Probe
open FomegaCollapse Scheme Fold

variable {X V E : Type} {G : Diagram V E X} {D : Alphabet X}
  {K : List Kind} {r i j : Nat} {v : V} {e f : E}

private theorem agree {L : List Kind} {k : Kind} {A : Con K k}
    (fit : A.Fits i) {s t : KSub K L}
    (eq : ∀ ⦃j⦄ (x : KVar K j), j.order ≤ i → s x = t x) :
    A.sub s = A.sub t := by
  induction A generalizing L with
  | var x => exact eq x fit
  | arr _ _ ih jh | ap _ _ ih jh => simp only [Con.sub,ih fit.1 eq,jh fit.2 eq]
  | lam _ ih | all _ _ ih =>
    simp only [Con.sub]
    congr 1
    apply ih fit.2
    intro j x h
    cases x with
    | top => rfl
    | old x => simp only [KSub.lift,eq x h]

theorem raise (S : Action D i K) (le : i ≤ r) :
    ∃ T : Action D r K, ∀ w (A : Con K .star), A.Fits i → T.run w A = S.run w A := by
  let op : X → KSub K K := fun a ⦃j⦄ x => if j.order ≤ i then S.op a x else .var x
  have keep (a : X) {k : Kind} {A : Con K k} (ha : A.Fits i) :
      A.sub (op a) = A.sub (S.op a) :=
    agree ha (fun ⦃_⦄ _ h => ite_eq_left h)
  have fit (a : X) : KSub.Fits r (op a) := by
    intro j x h
    by_cases b : j.order ≤ i
    · simp only [op,ite_eq_left b]
      exact (S.fits a x b).mono le
    · simp only [op,ite_eq_right b]
      exact h
  have swap (a b : X) (p : ¬ D.dep a b) : Commute (op a) (op b) := by
    intro A
    rw [Con.sub_sub,Con.sub_sub]
    apply Con.sub_congr
    intro j x
    by_cases h : j.order ≤ i
    · rw [show op a x = S.op a x from ite_eq_left h,show op b x = S.op b x from ite_eq_left h,
        keep _ (S.fits a x h),keep _ (S.fits b x h)]
      simpa only [Action.seq,Con.sub_id] using
        LiftSite.images S (Same.swap (u := []) p) x
    · simp only [op,ite_eq_right h,Con.sub]
      exact .refl _
  let T : Action D r K := ⟨op,fit,swap⟩
  refine ⟨T,?_⟩
  intro w A ha
  induction w generalizing A with
  | nil => rfl
  | cons a w ih =>
    simp only [Action.run,show T.op a = op a from rfl,keep a ha]
    exact ih _ (ha.sub (S.fits a))

theorem larger {p : V → Option Tm} (h : Dual.Literal D i G p) (le : i ≤ r) :
    Dual.Literal D r G p := by
  obtain ⟨K,S,A,B,out,inp,terms,links⟩ := h
  obtain ⟨T,keep⟩ := raise S le
  refine ⟨K,T,A,B,fun v => (out v).mono le, fun e => (inp e).mono le,
    fun v t eq => (terms v t eq).mono le,?_⟩
  intro e
  rw [keep _ _ (inp _),keep _ _ (out _),links e]

end TLCA12.Offset.PairShape.Probe
