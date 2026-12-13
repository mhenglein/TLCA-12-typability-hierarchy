import TLCA12.LongPathOpen

/-! Inspect one instance of a vertex. Its domain is exposed before
any choice of incoming edge, even if the result is quantified. -/
namespace TLCA12.Offset.LongPath
open FomegaCollapse Spine Cost

variable {V : List Kind} {Γ : OCtx V} {r q H j N : Nat}
  {A : Con V .star} {t : Tm}

private def keep (n : Nat) : Nat → Nat
  | 0 => 1
  | _+1 => n+2

private theorem alone {D T : Con V .star}
    (h : Ranked r (D :: T :: Γ) (t.ren (keep Γ.length)) A) : Ranked r [T] t A := by
  apply Ranked.unrename (keep Γ.length) h
  intro i X hi
  cases i with
  | zero => exact hi
  | succ i => simp [keep] at hi

theorem openNode (p : Proof r H q Γ (node j Γ.length) A)
    (cap : charge q (Γ.length+2) H ≤ N) :
    ∃ W, Nonempty (Window r j q N Γ A W) := by
  obtain ⟨W,ρ,T,_,ht,orig,body⟩ := p.view.fresh
  obtain ⟨D,_,main⟩ := body.view.forget
  obtain ⟨_,_,C,ch,_,last,hC⟩ := splitThree main
  have widen : block q (block q H) ≤ N :=
    Nat.le_trans (base q Γ.length _) cap
  refine ⟨W,⟨T,ht,orig,C,Nat.le_trans hC widen,?_,?_,?_⟩⟩
  · apply alone (D := D) (Γ := Γ.map (Con.ren ρ))
    · rw [Tm.tail_ren]
      exact last.ranked
  · intro i B L P he fit old
    obtain ⟨_,_,a,_⟩ := inspect ch (List.getElem?_eq_some_iff.mp he).choose
    have arg := a.weaken cap (Nat.le_refl _)
    have look : (D :: T :: Γ.map (Con.ren ρ))[i+2]? = some (B.ren ρ) := by simp [he]
    obtain ⟨s,k,l,hs⟩ := arg.argument look (old.ren ρ) fit
    refine ⟨s,k,l,?_⟩
    let Δ := D :: T :: Γ.map (Con.ren ρ)
    apply Ranked.unrename (Γ := Δ) (fun _ => Δ.length)
    · rw [Tm.seed_ren]
      exact hs
    · intro i X hi
      simp at hi
  · intro i B L P he fit old
    obtain ⟨_,_,_,b⟩ := inspect ch (List.getElem?_eq_some_iff.mp he).choose
    have arg := b.weaken cap (Nat.le_refl _)
    have look : (D :: T :: Γ.map (Con.ren ρ))[i+2]? = some (B.ren ρ) := by simp [he]
    obtain ⟨s,k,l,hs⟩ := arg.argument look (old.ren ρ) fit
    exact ⟨s,k,l,alone (D := D) (Γ := Γ.map (Con.ren ρ)) hs⟩

end TLCA12.Offset.LongPath
