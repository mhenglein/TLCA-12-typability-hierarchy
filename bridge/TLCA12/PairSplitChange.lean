import TLCA12.PairSplitPath

/-! A declaration at time i+1 cannot supply time j exactly when
the chain loses some use between j and i, endpoints included. -/
namespace TLCA12.Offset.PairSplit
open FomegaCollapse Scheme PairShape Network

variable {K : List Kind} {r : Nat} {s t : KSub K K}
  {X V E : Type} {G : Diagram V E X} {p : V → Option Tm}
  {A : V → Con K .star} {B : E → Con K .star}
  {P Q : Con K .star} {S : V → Prop} {v : V} {e : E} {i j n : Nat}

def Drop (r : Nat) (t : KSub K K) (P : Con K .star) (n : Nat) :=
  ¬ Supplies r (decl t P (n+1)) (decl t P n)

theorem gap (b : Bounded r K) (ht : KSub.Fits r t) (hp : P.Fits r)
    (d : Drop r t P n) (l : j ≤ n) (u : n < i) :
    ¬ Supplies r (decl t P i) (decl t P j) := by
  intro h
  exact d (((chain b ht hp (i := n+1) u).trans h).trans (chain b ht hp l))

theorem interval (b : Bounded r K) (ht : KSub.Fits r t) (hp : P.Fits r) :
    Supplies r (decl t P i) (decl t P j) ↔
    ∀ n, Drop r t P n → n < i → n < j := by
  constructor
  · intro h n d u
    exact Nat.lt_of_not_le (fun l => gap b ht hp d l u h)
  · intro h
    induction i with
    | zero => exact chain b ht hp (Nat.zero_le _)
    | succ i ih =>
      by_cases le : i < j
      · exact chain b ht hp le
      · have back : Supplies r (decl t P (i+1)) (decl t P i) :=
          Classical.byContradiction (fun d => le (h i d (Nat.lt_succ_self _)))
        exact back.trans (ih (fun n d lt => h n d (Nat.lt_succ_of_lt lt)))

theorem stable_iff (b : Bounded r K) (ht : KSub.Fits r t) (hp : P.Fits r) :
    Stable r t P ↔ ∃ m, ∀ n, Drop r t P n → n < m := by
  constructor
  · rintro ⟨m,h⟩
    refine ⟨m,?_⟩
    intro n d
    exact Nat.lt_of_not_le fun l => d ((h (n+1) (Nat.le.step l)).trans (chain b ht hp l))
  · rintro ⟨m,h⟩
    exact ⟨m,fun _ _ => (interval b ht hp).mpr fun n d _ => h n d⟩

end TLCA12.Offset.PairSplit
