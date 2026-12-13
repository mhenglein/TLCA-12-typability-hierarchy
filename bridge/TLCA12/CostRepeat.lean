import TLCA12.CostLink

/-!
Finite extraction for unrolled iterates at arbitrary constructor order.
Keep a *raw*, unnormalized result type until the last step.
-/
namespace TLCA12.Cost
open FomegaCollapse Spine

variable {V W Z : List Kind} {j : Kind} {r H q d n i : Nat} {Γ Δ : OCtx V}
  {A B C : Con V .star} {P : Con W .star} {t f x : Tm} {σ : KSub V Z}
open Tm

def test (j n : Nat) := Tm.tail j (Nat.repeat square n (.var 0))

theorem test_apply (j n : Nat) (x : Tm) :
    (test j n).sub (Tm.first x) = Tm.tail j (Nat.repeat square n x) := by
  have h : (Nat.repeat square n (.var 0)).sub (Tm.first x) = Nat.repeat square n x := by
    induction n with
    | zero => rfl
    | succ n ih => exact (Lower.square_sub _ _).trans (congrArg square ih)
  rw [test,tail_sub,h]

theorem test_step (j n : Nat) :
    (test j n).sub (Tm.first (square (.var 0))) = test j (n+1) := by
  rw [test_apply,test]
  congr 1
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg square ih

theorem test_start (j n : Nat) :
    (test j n).sub (Tm.first (seed j)) = Tm.tail j (chain j n) := by
  rw [test_apply]
  congr 1
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg square ih

/-- Keep one slot open. Each outer use supplies one substitution of
bounded raw height. No constructor beta-reduction takes place here. -/
theorem thread {j : Nat} (h : Proof r H q Γ (rep (witness j) x (n+1)) A) :
    ∃ (W : List Kind) (P C : Con W .star),
      P.Fits r ∧ Origin r P (originCost q H) A ∧
      height C ≤ payload q H + n*stepCost q H ∧ Ranked r [P] (test j n) C := by
  induction n generalizing V with
  | zero =>
    obtain ⟨Z,ρ,U,T,hf,_,_,o⟩ := h.split
    obtain ⟨L,⟨c⟩⟩ := link hf
    refine ⟨L,c.input,c.finishType,c.fits,?_,?_,c.finish⟩
    · simpa only [originCost,Nat.zero_add] using o c.source
    · simpa using c.budget
  | succ n ih =>
    obtain ⟨Z,ρ,U,T,hf,hx,_,o⟩ := h.split
    obtain ⟨L,⟨c⟩⟩ := link hf
    obtain ⟨W,P,C,hP,root,b,prev⟩ := ih hx
    obtain ⟨s,hs,ds,step⟩ := c.move hP root
    refine ⟨L,c.input,C.sub s,c.fits,?_,?_,?_⟩
    · simpa only [originCost,Nat.zero_add] using o c.source
    · rw [Nat.succ_mul,← Nat.add_assoc]
      exact Nat.le_trans (sub_height C _ ds) (Nat.add_le_add_right b _)
    · rw [← test_step]
      apply (prev.sub s hs).cut
      intro i R hi _
      cases i with
      | zero =>
        have eq : P.sub s = R := by simpa using hi
        exact eq ▸ step
      | succ i => simp at hi

/-- Input type, result type and ambient contexts are unrestricted. -/
theorem extract {j : Nat} (h : Proof r H q Γ (rep (witness j) x (n+2)) A) :
    ∃ (W : List Kind) (C : Con W .star),
      height C ≤ payload q H + (n+1)*stepCost q H ∧
      Ranked r [] (Tm.tail j (chain j n)) C := by
  obtain ⟨Z,ρ,U,T,hf,hx,_,_⟩ := h.split
  obtain ⟨L,⟨c⟩⟩ := link hf
  obtain ⟨W,P,C,hP,root,b,prev⟩ := thread hx
  obtain ⟨s,hs,ds,start⟩ := c.seedAt hP root
  refine ⟨L,C.sub s,?_,?_⟩
  · rw [Nat.succ_mul,← Nat.add_assoc]
    exact Nat.le_trans (sub_height C _ ds) (Nat.add_le_add_right b _)
  · have hnext := (prev.sub s hs).beta start
    rwa [test_start] at hnext

theorem unrolled {j : Nat} (h : Proof r H q Γ (rep (witness j) x (n+2)) A) :
    tower (j+1) n + 1 ≤ tower r (payload q H + (n+1)*stepCost q H) := by
  obtain ⟨W,C,hC,hterm⟩ := extract h
  have len := ((Steps.chain_normal j n).ranked hterm).leading
  have top := value_le_tower (safe_of_fits hterm.fits)
  exact Nat.le_trans len (Nat.le_trans top (tower_mono _ hC))

end TLCA12.Cost
