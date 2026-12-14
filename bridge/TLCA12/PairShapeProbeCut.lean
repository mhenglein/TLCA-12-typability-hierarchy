import TLCA12.PairShapeProbeProgram

/-! Two cuts force self-application independently of the unknown type
of the tuple. Only inversion at the third field is needed. -/
namespace TLCA12.Offset.PairShape.Probe
open FomegaCollapse Scheme Fold

variable {X V E : Type} {G : Diagram V E X} {D : Alphabet X}
  {K : List Kind} {r i j : Nat} {v : V} {e f : E}

private theorem subSteps {x y : Tm} (h : Steps x y) (σ : Nat → Tm) :
    Steps (x.sub σ) (y.sub σ) := by
  induction h generalizing σ with
  | refl => exact .refl _
  | trans _ _ ih jh => exact .trans (ih σ) (jh σ)
  | ap _ _ ih jh => exact .ap (ih σ) (jh σ)
  | lam _ ih => exact .lam (ih (Tm.lift σ))
  | beta x t =>
    have e : (t.sub (Tm.first x)).sub σ =
        (t.sub (Tm.lift σ)).sub (Tm.first (x.sub σ)) := by
      rw [Walk.twice,Walk.twice]
      congr 1
      funext i
      cases i with
      | zero => rfl
      | succ k => exact (Tm.sub_wk _ _).symm
    rw [e]
    exact .beta _ _

private theorem projectSteps {x y : Tm} (j : Nat) (h : Steps x y) :
    Steps (project j x) (project j y) := by
  induction j generalizing x y with
  | zero => exact .ap h (.refl _)
  | succ j ih => exact ih (.ap h (.refl _))

theorem reveal (d : V → List V) {v : V} {j : Nat} (hj : j < (d v).length)
    (σ : Nat → Tm) :
    Steps (project j (Cyclic.right ((program d v).sub σ))) (Cyclic.left (σ j)) := by
  rw [program,Cyclic.tripleCut]
  apply (projectSteps j (Cyclic.rightSteps ..)).trans
  have pick := subSteps (subSteps (project_steps hj) (fun i => Cyclic.left (.var i))) σ
  rw [project_cut,project_cut] at pick
  exact pick

theorem first (d : V → List V) (v : V) (σ : Nat → Tm) :
    Steps (Cyclic.left ((program d v).sub σ)) Fan.delta := by
  rw [program,Cyclic.tripleCut]
  exact Cyclic.leftSteps ..

private theorem forbid {zs : List (Nat × Nat)} {Γ : OCtx K} {T : Con K .star}
    {σ : Nat → Tm} (pos : (i,j) ∈ zs)
    (bad : Steps ((read (i,j)).sub σ) Fan.delta)
    (h : Ranked r Γ ((check zs).sub σ) T) : False := by
  induction zs generalizing T with
  | nil => contradiction
  | cons z zs ih =>
    obtain ⟨U,W,head,tail⟩ := h.inv_ap
    rcases List.mem_cons.mp pos with eq|mem
    · subst z
      have loop := (Steps.ap bad bad).ranked head
      apply Fan.noLoop
      exact Ranked.unrename (fun _ => Γ.length) loop (by simp)
    · exact ih mem tail

theorem clash {d : V → List V} {v u w : V} {σ τ ξ : Nat → Tm}
    {Γ : OCtx K} {T : Con K .star} (pos : (i,j) ∈ pairs d v) (hj : j < (d u).length)
    (hi : σ i = (program d u).sub τ) (hp : τ j = (program d w).sub ξ)
    (h : Ranked r Γ ((program d v).sub σ) T) : False := by
  rw [program,Cyclic.tripleCut] at h
  obtain ⟨_,_,_,test⟩ := Cyclic.lastField h
  apply forbid pos _ test
  rw [read,project_cut]
  change Steps (project j (Cyclic.right (σ i))) Fan.delta
  rw [hi]
  apply (reveal d hj τ).trans
  rw [hp]
  exact first ..

end TLCA12.Offset.PairShape.Probe
