import TLCA12.SpectrumReduce

/-! Exact templates at the order of the typing. The context is
bounded, and one closed substitution per color is chosen freely. -/
namespace TLCA12.Offset.Spectrum
open FomegaCollapse Scheme Network LiftSite

variable {V E X C : Type} {D : Alphabet X} {r : Nat} {G : Diagram V E X}
  {m : Mark G C} {p : V → Option Tm}

def Template (m : Mark G C) (p : V → Option Tm) (r : Nat) :=
  ∃ (K : List Kind) (A : V → Con K .star) (B : E → Con K .star) (f : C → KSub K []),
    Bounded r K ∧ (∀ c, KSub.Fits r (f c)) ∧
    (∀ v, (A v).Fits r) ∧ (∀ e, (B e).Fits r) ∧
    (∀ v t, p v = some t → Ranked r ((G.slots v).map B) t (A v)) ∧
    ∀ e, Ranked r [(A (G.src e)).sub (f (m.send e))] (.var 0) ((B e).sub (f (m.recv e)))

/-- When each color already denotes one word this works even at zero. -/
theorem uniform (w : C → List X) (send : ∀ e, G.give e = w (m.send e))
    (recv : ∀ e, G.take e = w (m.recv e)) (h : At D r G p) : Template m p r := by
  obtain ⟨K,S,A,B,b,t⟩ := trim h
  let δ : KSub K [] := fun ⦃j⦄ _ => Con.dummy [] j
  have fit : KSub.Fits r δ := fun ⦃_⦄ _ hx => Con.dummy_fits _ hx
  let f : C → KSub K [] := fun c ⦃_⦄ x => (S.seq (w c) x).sub δ
  refine ⟨K,A,B,f,b,fun c ⦃_⦄ x hx => (S.bound (w c) x hx).sub fit,
    t.out,t.input,t.term,?_⟩
  intro e
  have g := (t.edge e).sub δ fit
  rw [send,recv,← S.seq_eq,← S.seq_eq,List.map_cons,List.map_nil,Con.sub_sub,Con.sub_sub] at g
  exact g

theorem closeLetters (h : At (letters C) r m.simple p) : Template m p r :=
  uniform (G := m.simple) (m := ⟨m.send,m.recv⟩) (fun c => [c]) (fun _ => rfl) (fun _ => rfl) h

/-- For one separate letter per color the closed substitutions
themselves are a valid choice of action. -/
theorem letters_iff : At (letters C) r m.simple p ↔ Template m p r := by
  refine ⟨closeLetters,?_⟩
  rintro ⟨K,A,B,f,_,hf,ha,hb,term,test⟩
  let S : Action (letters C) r K :=
    ⟨fun c ⦃_⦄ x => (f c x).ren (fromEmpty K),
     fun c ⦃_⦄ x hx => (hf c x hx).ren _,fun _ _ h => (h trivial).elim⟩
  refine ⟨K,S,A,B,ha,hb,term,?_⟩
  intro e
  have g := (test e).ren (fromEmpty K)
  simp only [List.map_cons,List.map_nil,Con.sub_ren] at g
  exact g

theorem extract [DecidableEq X] [DecidableEq C] (colors : FiniteGraph C)
    (plan : Schedulable D m.sites) (hr : 1 ≤ r) (h : At D r G p) : Template m p r :=
  closeLetters (reduce colors plan hr h)

end TLCA12.Offset.Spectrum
