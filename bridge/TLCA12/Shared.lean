import TLCA12.SharedCount

/-!
Iterating a fixed endomorphism. After a constant initial table each
further call costs exactly two allocations. One is the new raw
application and one is its proof line. The lookup is shared.
-/
namespace TLCA12.Shared
open FomegaCollapse Tm Cost Spine

variable {r j n : Nat} {V : List Kind} {Γ : OCtx V}
  {A B : Con V .star} {f x t : Tm} {L : List Entry}

theorem Table.ap (ok : Table r L) (hf : Entry.goal Γ f (.arr A B) ∈ L)
    (hx : Entry.goal Γ x A ∈ L) (hb : Entry.con B ∈ L) :
    Table r (.goal Γ (.ap f x) B :: .raw (.ap f x) :: L) := by
  obtain ⟨g,u,_⟩ := ok.fields hf
  obtain ⟨_,v,a⟩ := ok.fields hx
  have next := ok.add (Make.ap (f := f) (x := x)) (by simp [u,v])
  exact next.add (.infer (.ap (A := A))) (by simp [g,hb,hf,hx,a])

theorem Table.lam (ok : Table r L) (h : Entry.goal (A::Γ) t B ∈ L) (ha : A.Fits r)
    (g : Entry.ctx Γ ∈ L) (ab : Entry.con (.arr A B) ∈ L) :
    Table r (.goal Γ (.lam t) (.arr A B) :: .raw (.lam t) :: L) := by
  have raw := (ok.fields h).2.1
  have next := ok.add (Make.lam (t := t)) (by simp [raw])
  exact next.add (.infer (.lam ha)) (by simp [g,ab,h])

private theorem iterate (ok : Table r L) (hf : Entry.goal Γ f (.arr A A) ∈ L)
    (hx : Entry.goal Γ x A ∈ L) (k : Nat) :
    ∃ M, Table r M ∧ M.length = L.length + 2*k ∧
      (∀ z ∈ L, z ∈ M) ∧ Entry.goal Γ (rep f x k) A ∈ M := by
  induction k with
  | zero => exact ⟨L,ok,by simp,fun _ h => h,hx⟩
  | succ k ih =>
    obtain ⟨M,tab,count,keep,prev⟩ := ih
    have step := tab.ap (keep _ hf) prev (tab.fields prev).2.2
    refine ⟨_,step,?_,fun z hz => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (keep z hz)),
      List.mem_cons_self⟩
    rw [List.length_cons,List.length_cons,count]
    omega

theorem linear (h : Ranked r [] t (.arr A A)) :
    ∃ c, ∀ k, ProofAt r [] (.ap (num k) t) (.arr A A) (2*k+c) := by
  let E := A.arr A
  let G := [A,E]
  let deps : List Entry :=
    [.goal [] t E,.goal G (.var 0) A,.goal G (.var 1) E,.ctx [E],.con (E.arr E)]
  have ready : ∀ z ∈ deps, Available r z := by
    simp only [deps,List.forall_mem_cons]
    exact ⟨build h,build (.var rfl h.fits.1),build (.var rfl h.fits),contexts _,
      expr _,by simp⟩
  obtain ⟨L,ok,mem⟩ := collect ready
  simp only [deps,List.forall_mem_cons] at mem
  obtain ⟨ht,hx,hf,he,hee,_⟩ := mem
  obtain ⟨nil,_,et⟩ := ok.fields ht
  refine ⟨L.length + 6,?_⟩
  intro k
  obtain ⟨M,tab,sz,keep,prev⟩ := iterate ok hf hx k
  have inner := tab.lam prev h.fits.1 (keep _ he) (keep _ et)
  have outer := inner.lam List.mem_cons_self h.fits
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (keep _ nil)))
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (keep _ hee)))
  have lift (z) (hz : z ∈ L) :
      z ∈ Entry.goal [] (num k) (E.arr E) :: .raw (num k) ::
          .goal [E] (.lam (rep (.var 1) (.var 0) k)) E ::
          .raw (.lam (rep (.var 1) (.var 0) k)) :: M :=
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (keep z hz))))
  have done := outer.ap List.mem_cons_self (lift _ ht) (lift _ et)
  refine ⟨_,done,?_,List.mem_cons_self⟩
  simp only [List.length_cons,sz]
  omega

private theorem chainDepth (k : Nat) : depth (rep (.var 1) (.var 0) k) = k+1 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [rep,depth,ih,depth]; omega

/-- A linear lower bound from syntax alone, valid at the source too. -/
theorem rawLower (h : ProofAt r Γ (.ap (num j) t) A n) : 2*j+8 ≤ n := by
  have d := h.twice
  simp only [depth,num,chainDepth] at d
  omega

theorem gap {g m : Nat} (h : ProofAt r Γ (family (r+g) (scale m)) A n) :
    tower (g+1) m < n := by
  simpa only [Nat.max_self] using separation h.charged

theorem hierarchy (r g : Nat) (hr : 1 ≤ r) :
    ∃ (A : Con [] .star) (c : Nat), ∀ m,
      let k := scale m + 2
      let M := family (r+g) (scale m)
      ProofAt (r+g+1) [] M (.arr A A) (2*k+c) ∧
      (∀ {V : List Kind} {Γ : OCtx V} {B n}, ProofAt (r+g+1) Γ M B n → 2*k+8 ≤ n) ∧
      (∃ (B : Con [.star] .star) (n : Nat), ProofAt r [] M B n) ∧
      ∀ {V : List Kind} {Γ : OCtx V} {B n}, ProofAt r Γ M B n → tower (g+1) m < n := by
  obtain ⟨c,src⟩ := linear (Positive.witness (r+g))
  refine ⟨Positive.sigma (r+g) [],c,?_⟩
  intro m
  obtain ⟨B,_,_,p⟩ := firstOrder (r+g) (scale m)
  exact ⟨src _,fun t => rawLower t,⟨B,adequate.mp (p.ranked.mono hr)⟩,fun t => gap t⟩

end TLCA12.Shared
