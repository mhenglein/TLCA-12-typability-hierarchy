import FrontierResearch.Lowering.NestCore

namespace FrontierResearch.Lowering.NestPath
open Problem5 Problem5.Omega Subject SingleRedex FixedOperator
open CriticalDemands (context)
open FreeHeadLowering (bottom)
open NormalHead (Develop)
open BatchSpec (Active Returns Once Limits unary fixed flexible mixed)
open Batch (Offers)
open UniformArrowOperand (calls)
open CriticalPositiveCall (declaration)
open NestSpec

open NestCore (Ready)

/-- k copies of the function body after contracting all k calls. -/
def expand (b : Term) : Nat → Term → Term
  | 0, v => v
  | k+1, v => inst b (expand b k v)

/-- The k-fold substitution can finish in one final parallel round. -/
def Ends (b : Term) (k : Nat) (m : Term) :=
  ∃ V w, Develop m V ∧ Develop (expand b k V) w ∧ redexes w = 0

theorem two : Ends b 2 m ↔ Ready b m := Iff.rfl

theorem shorter (used : 0 < occurrences 0 b) (endk : Ends b (k+1) m) : Ends b k m := by
  obtain ⟨V,w,prep,last,nf⟩ := endk
  obtain ⟨u,step,nu,_⟩ := BatchAdvance.recover (v := expand b k V) used last nf
  exact ⟨V,u,prep,step,nu⟩

/-- A longer successful final development implies the two-call premise.
Every contraction in that development has to keep its developed argument. -/
theorem ready (used : 0 < occurrences 0 b) (le : 2 ≤ k) (endk : Ends b k m) :
    Ready b m := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases h : 2 ≤ k
    · exact ih h (shorter used endk)
    · obtain rfl : k = 1 := by omega
      exact two.mp endk

/-- Each pair holds its actual call count and original raw operand.
As in C211 the receiver consumes the last list entry first. -/
def body : List (Nat × Term) → Term
  | [] => .var 1
  | (k,m) :: xs => .app (body xs) (chain (.var 0) k (rename Nat.succ m))

def program (b : Term) (xs : List (Nat × Term)) :=
  Term.app (.lam (body xs)) (.lam b)

private theorem prepare (used : 0 < occurrences 0 b) (step : Develop v V) (k : Nat) :
    Develop (inst (chain (.var 0) k (rename Nat.succ v)) (.lam b)) (expand b k V) := by
  induction k with
  | zero =>
    have eq : inst (rename Nat.succ v) (.lam b) = v := by
      simp only [inst,TermCandidates.subst_rename]
      exact (VariableSpine.subst_vars v id).trans (rename_id _)
    rw [chain,eq]
    exact step
  | succ k ih => exact .beta (.refl b) ih used

private theorem rounds (used : 0 < occurrences 0 b) (xs : List (Nat × Term))
    (ok : ∀ x ∈ xs, Ends b x.1 x.2) :
    ∃ n w, Develop (inst (body xs) (.lam b)) n ∧ Develop n w ∧
      redexes w = 0 ∧ ∀ c, w ≠ .lam c := by
  induction xs with
  | nil => exact ⟨.var 0,.var 0,.var _,.var _,rfl,by simp⟩
  | cons x xs ih =>
    obtain ⟨k,m⟩ := x
    obtain ⟨f,g,first,last,nf,ne⟩ := ih (fun y h => ok y (by simp [h]))
    obtain ⟨V,w,step,finish,nw⟩ := ok (k,m) (by simp)
    refine ⟨_,_,.app first (prepare used step k),.app last finish,?_,by simp⟩
    cases g with
    | lam c => exact (ne c rfl).elim
    | app | var => unfold redexes; rw [nf,nw]; rfl

theorem three (used : 0 < occurrences 0 b) (ne : xs ≠ [])
    (ok : ∀ x ∈ xs, 0 < x.1 ∧ Ends b x.1 x.2) :
    ∃ a c w, Develop (program b xs) a ∧ Develop a c ∧ Develop c w ∧ redexes w = 0 := by
  obtain ⟨n,w,l,r,nf,_⟩ := rounds used xs (fun x h => (ok x h).2)
  have outer : 0 < occurrences 0 (body xs) := by
    cases xs with
    | nil => contradiction
    | cons x xs =>
      obtain ⟨k,v⟩ := x
      have pos : 0 < k := (ok (k,v) (by simp)).1
      cases k with
      | zero => omega
      | succ => simp [body,chain,occurrences]; omega
  exact ⟨_,n,w,.beta (.refl _) (.refl _) outer,l,r,nf⟩

end FrontierResearch.Lowering.NestPath
