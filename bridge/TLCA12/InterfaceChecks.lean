import TLCA12.InterfaceCriterion

namespace TLCA12.Interface.Checks
open FomegaCollapse Network

def mark (s : Shape) (v : Bool) := if v then some s else none

/-- Two copies of the same input do not need separate types. -/
theorem markedCycle (s : Shape) (p : Bool → Option Tm)
    (src : Possible (mark s) (fun v => [!v,!v]) p) :
    Bounded 1 (mark s) (fun v => [!v,!v]) p := by
  have fin : FiniteGraph Bool := ⟨[false,true],by simp,fun v => by cases v <;> simp⟩
  apply descend fin _ src
  let g := residual (fun v => [!v,!v]) (mark s)
  have step {u v : Bool} (h : u ∈ g v) : u = false ∧ v = true := by
    cases v <;> simp_all [g,residual,mark]
  have start {u v : Bool} {n : Nat} (h : Walk g u v n) : u = v ∨ u = false := by
    induction h with
    | nil => exact .inl rfl
    | snoc _ he ih =>
      exact .inr (ih.elim (fun e => e.trans (step he).1) id)
  rintro v ⟨n,hw⟩
  cases hw with
  | snoc tail edge =>
    obtain ⟨e,f⟩ := step edge
    have h := start tail
    simp [e,f] at h

/-- A mark elsewhere does not affect a separate loop. -/
theorem missed (s : Shape) (r : Nat) :
    ∃ p, Normal p ∧ Bounded (r+1) (mark s) (fun v => [v]) p ∧
      ¬ AtOrder r (fun v => [v]) p := by
  have cyc : ¬ Acyclic (residual (fun v => [v]) (mark s)) := by
    intro ac
    exact ac false ⟨0,.snoc .nil (by simp [residual,mark])⟩
  obtain ⟨p,n,h,f⟩ := strict cyc r
  exact ⟨p,n,h,fun t => Nat.lt_irrefl _ (f r t)⟩

theorem nested (x : KVar K .star) (i j : Kind) :
    Matches (Con.all i ((Con.arr (.var x) (.all j ((Con.var x).ren KRen.wk))).ren KRen.wk))
      (.arrow .leaf .leaf) :=
  .vac i (.arr (variableMatches x) (.vac j (variableMatches x)))

end TLCA12.Interface.Checks
