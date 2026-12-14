import TLCA12.PairShapeExact

/-! Universally closing after each iterate gives an increasing chain
for the variable judgement. Stabilization only asks for reverse use. -/
namespace TLCA12.Offset.PairSplit
open FomegaCollapse Scheme PairShape Network

variable {K : List Kind} {r : Nat} {s t : KSub K K}
  {X V E : Type} {G : Diagram V E X} {p : V → Option Tm}
  {A : V → Con K .star} {B : E → Con K .star}
  {P Q : Con K .star} {S : V → Prop} {v : V} {e : E} {i j n : Nat}

def decl (t : KSub K K) (P : Con K .star) (n : Nat) := close (steps t n P)

def Supplies (r : Nat) (C D : Con [] .star) :=
  Ranked r [C] (.var 0) D

def Stable (r : Nat) (t : KSub K K) (P : Con K .star) :=
  ∃ i, ∀ j, i ≤ j → Supplies r (decl t P j) (decl t P i)

theorem Supplies.trans {C D F : Con [] .star}
    (a : Supplies r C D) (b : Supplies r D F) : Supplies r C F :=
  changeInput a b

def power (t : KSub K K) : Nat → KSub K K
  | 0 => KSub.identity
  | n+1 => fun ⦃_⦄ x => (power t n x).sub t

theorem powerFit (ht : KSub.Fits r t) (n : Nat) : KSub.Fits r (power t n) := by
  induction n with
  | zero => exact fun ⦃_⦄ _ h => h
  | succ n ih => exact fun ⦃_⦄ x h => (ih x h).sub ht

theorem powerEq (t : KSub K K) (n : Nat) (P : Con K .star) :
    P.sub (power t n) = steps t n P := by
  induction n with
  | zero => exact Con.sub_id _
  | succ n ih =>
    rw [steps,← ih,Con.sub_sub]
    rfl

theorem fits (b : Bounded r K) (ht : KSub.Fits r t) (hp : P.Fits r) (n : Nat) :
    (decl t P n).Fits r :=
  close_fits b (steps_fit ht hp _)

theorem chain (b : Bounded r K) (ht : KSub.Fits r t) (hp : P.Fits r) (le : i ≤ j) :
    Supplies r (decl t P i) (decl t P j) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le le
  apply introduce b
  rw [steps_add,← powerEq]
  exact eliminate b (.var rfl ((fits b ht hp i).ren _)) _ (powerFit ht _)

theorem settle (b : Bounded r K) (ht : KSub.Fits r t) (hp : P.Fits r)
    (h : Stable r t P) :
    ∃ k, ∀ i j, k ≤ j → Supplies r (decl t P i) (decl t P j) := by
  obtain ⟨k,g⟩ := h
  refine ⟨k,?_⟩
  intro i j hj
  rcases Nat.le_total k i with h|h
  · exact (g i h).trans (chain b ht hp hj)
  · exact chain b ht hp (Nat.le_trans h hj)

end TLCA12.Offset.PairSplit
