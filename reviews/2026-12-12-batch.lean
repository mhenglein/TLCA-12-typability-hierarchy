import FrontierResearch.Lowering.Batch

/-! Check the universal quantifiers against several raw programs. -/
namespace BatchReview
open FrontierResearch FrontierResearch.Problem5 FrontierResearch.Lowering
open Subject SingleRedex FixedOperator NormalHead
open FreeHeadLowering (bottom)
open CriticalDemands (context)
open BatchSpec (Ready Active Returns)

private abbrev x := Term.var 0
private abbrev y := Term.var 1
private abbrev I := Term.identity
private abbrev D := Term.selfApp
private abbrev L := Term.lam (.lam (.app x y))
private abbrev both := Term.lam (.lam (.app x (.app y y)))
private abbrev eta := Term.lam (.app y x)

private abbrev xy := Term.app x y
private abbrev chain := Term.app x xy
private abbrev extra := Term.app xy y
private abbrev nested := Term.lam (.app y (.app y x))
private abbrev pair := Term.app (.app y (.app x x)) extra
private abbrev takesI := Term.app (.app x I) y

private theorem ready (nf : redexes v = 0)
    (test : (normalDevelopment (inst b v)).isSome = true) : Ready b v := by
  cases h : normalDevelopment (inst b v) with
  | none => simp [h] at test
  | some w => exact ⟨nf,w,(normalDevelopment_iff.mp h)⟩

private theorem reject (test : normalDevelopment (inst b v) = none) : ¬ Ready b v := by
  rintro ⟨_,w,h,nf⟩
  rw [normalDevelopment_complete h nf] at test
  contradiction

-- Each of the three syntactic restrictions is exercised in both directions.
example : Active D ∧ ¬ Returns D ∧ ¬ Active L ∧ Returns L ∧
    Active both ∧ Returns both := by
  simp [Active, Returns, D, Term.selfApp]
  all_goals decide

example : Ready chain D ∧ Ready chain L ∧ ¬ Ready chain both :=
  ⟨ready rfl (by decide),ready rfl (by decide),reject (by decide)⟩
example : Ready xy both ∧ Ready (.app x x) L ∧ ¬ Ready (.app x x) D :=
  ⟨ready rfl (by decide),ready rfl (by decide),reject (by decide)⟩
example : Ready extra D ∧ ¬ Ready extra L ∧ ¬ Ready takesI D :=
  ⟨ready rfl (by decide),reject (by decide),reject (by decide)⟩

-- Without an active or a returning input, the identity and eta can
-- still need to share one declaration. The last body rules out I too.
example : Ready pair I ∧ Ready pair eta ∧ ¬ Ready pair D ∧ ¬ Ready pair L :=
  ⟨ready rfl (by decide),ready rfl (by decide),reject (by decide),reject (by decide)⟩
example : Ready takesI eta ∧ ¬ Ready takesI I :=
  ⟨ready rfl (by decide),reject (by decide)⟩

private def allReady (b : Term) (vs : List Term) (n : Nat) : Bool :=
  vs.all fun v => decide (redexes v = 0) &&
    (normalDevelopment (inst b v)).isSome && decide (freeWidth v ≤ n)

private theorem checked (ok : allReady b vs n = true) :
    ∀ v ∈ vs, Ready b v ∧ freeWidth v ≤ n := by
  intro v mem
  have hx := List.all_eq_true.mp ok v mem
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hx
  exact ⟨ready hx.1.1 hx.1.2,hx.2⟩

private theorem client (nf : redexes b = 0) (small : freeWidth (.lam b) ≤ 1)
    (inputs : allReady b vs 1 = true) : F1.HasType [] [bottom] (Batch.program b vs) bottom :=
  Batch.at_bottom (k := 0) nf vs small (checked inputs)

-- This is literally (λd.z (d Δ) (d L)) (λx.x (x z)). The list
-- convention puts the last element next to the receiver.
example : Batch.program chain [L,D] =
    .app (.lam (.app (.app y (.app x D)) (.app x L))) (.lam chain) := rfl

theorem closed : F1.HasType [] [] (.lam (Batch.program chain [L,D])) (.arr bottom bottom) := by
  exact .lam (.all (.var rfl)) (client rfl (by decide) (by decide))

example : freeWidth (.lam (Batch.program chain [L,D])) = 0 := by decide

-- The same p has to work for two different lists and two different
-- context sizes. The free variable at index 7 is allowed only in the latter.
theorem same : ∃ p, F1.HasType [] [bottom] (.lam chain) p ∧
    F1.HasType [] [p,bottom] (RoundPairSelf.body [D,L]) bottom ∧
    F1.HasType [] (p :: context 8) (RoundPairSelf.body [.var 7,I,D]) bottom := by
  obtain ⟨p,h⟩ := Batch.shared (b := chain) rfl
  obtain ⟨op,first⟩ := h [D,L] 0 (by decide) (checked (by decide))
  exact ⟨p,op,first,(h [.var 7,I,D] 7 (by decide) (checked (by decide))).2⟩

example : ∃ a c w, Develop (Batch.program nested [D,L]) a ∧ Develop a c ∧
    Develop c w ∧ redexes w = 0 :=
  Batch.three (by decide) (by decide) (fun v hv =>
    (checked (show allReady nested [D,L] 1 = true by decide) v hv).1)

example : F1.HasType [] [bottom] (Batch.program nested [D,L]) bottom :=
  client rfl (by decide) (by decide)
example : F1.HasType [] [bottom] (Batch.program xy [both,D,L]) bottom :=
  client rfl (by decide) (by decide)
example : F1.HasType [] [bottom] (Batch.program (.app x x) [I,L]) bottom :=
  client rfl (by decide) (by decide)
example : F1.HasType [] [bottom] (Batch.program extra [D,I]) bottom :=
  client rfl (by decide) (by decide)
example : F1.HasType [] [bottom] (Batch.program pair [I,eta]) bottom :=
  client rfl (by decide) (by decide)
example : F1.HasType [] [bottom] (Batch.program takesI [eta]) bottom :=
  client rfl (by decide) (by decide)

-- These two terms type even though the selected path would erase.
example : F1.Typable (Batch.program y [D]) := by
  apply Batch.typable rfl
  intro v mem
  simp only [List.mem_singleton] at mem
  subst v
  exact ready rfl (by decide)
example : F1.Typable (Batch.program x []) := Batch.typable rfl _ (by simp)

end BatchReview
