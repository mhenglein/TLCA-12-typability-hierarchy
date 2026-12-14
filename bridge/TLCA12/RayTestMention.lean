import TLCA12.RayTestRay

/-! Actual free occurrences in raw terms. A term can be written in a
smaller list of slots exactly when all its free positions are in range
of the position map. Capture under binders is excluded. -/
namespace TLCA12.Offset.RayTest
open FomegaCollapse Scheme Network Adapter WalkTest CrossTest PairShape.Probe

variable {X V E : Type} {D : Alphabet X} {G : Diagram V E X}
  {s t : List X} {p : List E} {e : E} {u v : V} {x : X} {i j n : Nat}

def Mentions : Tm → Nat → Prop
  | .var i,j => i = j
  | .ap f t,j => Mentions f j ∨ Mentions t j
  | .lam t,j => Mentions t (j+1)

theorem inScope {m : Tm} {K} {Γ : OCtx K} {A}
    (h : Ranked i Γ m A) : ∀ j, Mentions m j → j < Γ.length := by
  induction h with
  | var h _ =>
    rintro _ rfl
    exact List.getElem?_eq_some_iff.mp h |>.choose
  | ap _ _ ih jh =>
    intro j a
    exact Or.elim a (ih j) (jh j)
  | lam _ _ ih => exact fun j a => Nat.lt_of_succ_lt_succ (ih (j+1) a)
  | gen _ _ ih => simpa [OCtx.wk] using ih
  | inst _ _ _ ih | conv _ _ _ ih => exact ih

theorem range {ρ : Nat → Nat} {m : Tm} (a : Mentions (m.ren ρ) i) :
    ∃ j, ρ j = i := by
  induction m generalizing ρ i with
  | var j => exact ⟨j,a⟩
  | ap f t ih jh => exact Or.elim a (fun h => ih h) (fun h => jh h)
  | lam m ih =>
    obtain ⟨j,h⟩ := ih (ρ := Tm.up ρ) (i := i+1) a
    cases j with
    | zero => cases h
    | succ j => exact ⟨j,Nat.succ.inj h⟩

theorem compress {ρ : Nat → Nat} (m : Tm)
    (ok : ∀ i, Mentions m i → ∃ j, ρ j = i) : ∃ l : Tm, l.ren ρ = m := by
  induction m generalizing ρ with
  | var i =>
    obtain ⟨j,h⟩ := ok i rfl
    exact ⟨.var j,congrArg Tm.var h⟩
  | ap f t ih jh =>
    obtain ⟨g,a⟩ := ih (ρ := ρ) (fun i h => ok _ (.inl h))
    obtain ⟨s,b⟩ := jh (ρ := ρ) (fun i h => ok _ (.inr h))
    exact ⟨.ap g s,by rw [Tm.ren,a,b]⟩
  | lam t ih =>
    have up : ∀ i, Mentions t i → ∃ j, Tm.up ρ j = i := by
      rintro (_|i) h
      · exact ⟨0,rfl⟩
      obtain ⟨j,b⟩ := ok i h
      exact ⟨j+1,congrArg Nat.succ b⟩
    obtain ⟨s,h⟩ := ih up
    exact ⟨.lam s,congrArg Tm.lam h⟩

theorem renNormal {t : Tm} (a : t.Normal) (ρ : Nat → Nat) : (t.ren ρ).Normal := by
  induction t generalizing ρ with
  | var => trivial
  | lam t ih => exact ih a _
  | ap f t ih jh =>
    refine ⟨ih a.1 _,jh a.2.1 _,?_⟩
    intro b eq
    cases f with
    | lam s => exact a.2.2 s rfl
    | _ => cases eq

end TLCA12.Offset.RayTest
