import TLCA12.LiftSiteProbe

/-! Remove unused high kinds before quantifying over the ambient
parameters. Projection to a subcontext preserves the entire action. -/
namespace TLCA12.Offset.LiftSite
open FomegaCollapse Scheme
variable {K W : List Kind} {X V E : Type} {D : Alphabet X} {i : Nat}
  {δ : KSub K W} {ρ : KRen W K}

theorem bound {j : Kind} (h : Bounded i K) (x : KVar K j) : j.order ≤ i := by
  induction x with
  | top => exact h _ List.mem_cons_self
  | old _ ih => exact ih (fun k hk => h k (List.mem_cons_of_mem _ hk))

private theorem restore
    (back : ∀ A : Con K .star, A.Fits i → (A.sub δ).ren ρ = A)
    {j : Kind} (A : Con K j) (ha : A.Fits i) : (A.sub δ).ren ρ = A := by
  induction j with
  | star => exact back A ha
  | arr k j _ ih =>
    have hk : k.order ≤ i := by
      have := ha.order
      simp only [Kind.order] at this
      omega
    have e := ih (.ap A (Con.dummy K k)) ⟨ha,Con.dummy_fits _ hk⟩
    simp only [Con.sub,Con.ren,Con.ap.injEq] at e
    exact eq_of_heq e.2.1

theorem trim {G : Diagram V E X} {p : V → Option Tm} (h : At D i G p) :
    ∃ (W : List Kind) (S : Action D i W) (A : V → Con W .star) (B : E → Con W .star),
      Bounded i W ∧ Realizes G p S A B := by
  obtain ⟨K,S,A,B,ht⟩ := h
  obtain ⟨W,δ,ρ,b,f,back⟩ := restrict i K
  let op : X → KSub W W := fun a ⦃_⦄ x => (S.op a (ρ x)).sub δ
  have commute {j : Kind} {T : Con K j} (fit : T.Fits i) (a : X) :
      (T.sub δ).sub (op a) = (T.sub (S.op a)).sub δ := by
    let u : KSub K W := fun ⦃_⦄ x => (S.op a x).sub δ
    rw [Con.sub_sub T (S.op a) δ]
    exact (Con.ren_sub (T.sub δ) ρ u).symm.trans (congrArg (Con.sub u) (restore back T fit))
  have swap (a c : X) (dep : ¬ D.dep a c) : Commute (op a) (op c) := by
    intro T
    rw [Con.sub_sub,Con.sub_sub]
    apply Con.sub_congr
    intro j x
    have eq := images S (Same.swap (u := []) dep) (ρ x)
    simp only [Action.seq,Con.sub_id] at eq
    unfold op
    rw [commute (S.fits a _ (bound b x)),commute (S.fits c _ (bound b x))]
    exact eq.sub δ
  let R : Action D i W :=
    ⟨op,fun a ⦃_⦄ x hx => (S.fits a _ hx).sub f,swap⟩
  have run (w) {T : Con K .star} (fit : T.Fits i) :
      R.run w (T.sub δ) = (S.run w T).sub δ := by
    induction w generalizing T with
    | nil => rfl
    | cons a w ih =>
      simp only [Action.run]
      rw [show R.op a = op a from rfl,commute fit a]
      exact ih (fit.sub (S.fits a))
  refine ⟨W,R,fun v => (A v).sub δ,fun e => (B e).sub δ,b,fun v => (ht.out v).sub f,
    fun e => (ht.input e).sub f,?_,?_⟩
  · intro v m eq
    simpa only [List.map_map,Function.comp_def] using (ht.term v m eq).sub δ f
  · intro e
    rw [run _ (ht.out _),run _ (ht.input _)]
    exact (ht.edge e).sub δ f

end TLCA12.Offset.LiftSite
