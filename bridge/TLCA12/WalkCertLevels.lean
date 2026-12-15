import TLCA12.WalkCertTower

/-! Arbitrarily high finite least orders, although every finite
fragment of each instance has an order-zero witness. -/
namespace TLCA12.Offset.Pattern.WalkRay
open FomegaCollapse Spine

def level (q n : Nat) := tower (q+1) n

theorem cumulative (q n : Nat) : total (level q) n ≤ tower (q+1) n := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    rw [total]
    apply Nat.le_trans (Nat.add_le_add_right ih _)
    unfold level
    rw [tower_succ,tower_succ,← Nat.mul_two,← Nat.pow_succ]
    exact Nat.pow_le_pow_right (by decide) (tower_strict q (Nat.lt_succ_self _))

theorem ceiling (q : Nat) : (graph (level q)).Solution (q+2) := by
  apply graph_iff.mpr
  apply nonlinear
  exact ⟨0,1,fun n => by simpa using cumulative q n⟩

theorem floor (q : Nat) : ¬(graph (level q)).Solution q := by
  intro h
  obtain ⟨a,b,p⟩ := (graph_iff.mp h).growth
  obtain ⟨n,e⟩ := exceed q (a+b) b
  have u := p (n+1)
  rw [total,Nat.mul_succ,show a+(b*n+b) = a+b+b*n by omega] at u
  unfold level at u
  omega

theorem gap (q : Nat) :
    Judgements (level q) (q+2) ∧ ∀ r ≤ q, ¬ Judgements (level q) r :=
  ⟨judgement.mpr (graph_iff.mp (ceiling q)),
    fun _ le h => floor q ((graph_iff.mpr (judgement.mp h)).raise le)⟩

end TLCA12.Offset.Pattern.WalkRay
