import TLCA12.WalkTestCut

/-! The third field checks every marked nonempty entry at its vertex.
Inversion and subject reduction rule out one exposed entry. -/
namespace TLCA12.Offset.WalkTest
open FomegaCollapse Scheme Return

variable {X V E : Type} {D : Alphabet X} {G : Diagram V E X}
  {s t : List X} {p : List E} {e : E} {v : V} {K : List Kind} {r : Nat}


variable [DecidableEq E] {ps ms : List (List E)}

omit [DecidableEq E] in
private theorem forbid {qs : List (List E)} {Γ : OCtx K} {T : Con K .star}
    {σ : Nat → Tm} {f : List E → Tm} (mem : p ∈ qs)
    (bad : Steps ((f p).sub σ) Fan.delta) (h : Ranked r Γ ((check f qs).sub σ) T) : False := by
  induction qs generalizing T with
  | nil => contradiction
  | cons q qs ih =>
    obtain ⟨U,W,head,tail⟩ := h.inv_ap
    rcases List.mem_cons.mp mem with eq|rest
    · subst q
      have loop := (Steps.ap bad bad).ranked head
      apply Fan.noLoop
      exact Ranked.unrename (fun _ => Γ.length) loop (by simp)
    · exact ih rest tail

theorem reject (h : At D r G (labels G ps ms)) (c : Covers ps ms) (ne : [] ∉ ms) :
    Clear D G ms := by
  obtain ⟨K,S,A,B,g⟩ := h
  intro p mem v l t ht
  have use : p ∈ visible G ms v := marked.mpr ⟨mem,l,fun eq => ne (eq ▸ mem)⟩
  obtain ⟨σ,typed,bad⟩ := expose g c (c.full p mem) l ht
  rw [program,Cyclic.tripleCut] at typed
  obtain ⟨_,_,_,test⟩ := Cyclic.lastField typed
  exact forbid use bad test

end TLCA12.Offset.WalkTest
