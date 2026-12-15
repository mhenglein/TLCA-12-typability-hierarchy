import TLCA12.WalkCertTower

/-! A uniform reduction from an existential-universal predicate.
At stage n we try one candidate against the first n+1 tests. A failure
advances it by one and emits a single very long block of arrows. -/
namespace TLCA12.Offset.Pattern.WalkRay
open FomegaCollapse
variable {D : Nat → Nat} {R : Nat → Nat → Bool} {r : Nat}

theorem eventually_linear (h : ∃ N, ∀ n ≥ N, D n = 1) : Growth D 0 := by
  obtain ⟨N,f⟩ := h
  refine ⟨total D N,1,fun n => ?_⟩
  rw [Spine.tower_zero,Nat.one_mul]
  by_cases e : n ≤ N
  · exact Nat.le_trans (total_mono e) (Nat.le_add_right ..)
  induction n with
  | zero => omega
  | succ n ih =>
    rw [total,f n (by omega)]
    by_cases b : n ≤ N
    · have := total_mono (D := D) b
      omega
    · have := ih b
      omega

def trial (R : Nat → Nat → Bool) : Nat → Nat
  | 0 => 0
  | n+1 =>
    let k := trial R n
    if (List.range (n+1)).all (R k) then k else k+1

def blocks (R : Nat → Nat → Bool) (n : Nat) :=
  if trial R n = trial R (n+1) then 1 else diagonal n

private theorem bounded {k : Nat} (h : ∀ j, R k j = true) (n : Nat) :
    trial R n ≤ k := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    by_cases t : trial R n = k
    · have p : (List.range (n+1)).all (R k) = true := List.all_eq_true.mpr (fun j _ => h j)
      rw [trial]
      simp only [t,p,↓reduceIte,Nat.le_refl]
    · rw [trial]
      split <;> omega

private theorem mono (i j : Nat) (le : i ≤ j) : trial R i ≤ trial R j := by
  induction le with
  | refl => exact Nat.le_refl _
  | step _ ih =>
    rw [trial]
    split <;> omega

theorem stable (h : ∃ k, ∀ j, R k j = true) :
    ∃ N, ∀ n ≥ N, blocks R n = 1 := by
  obtain ⟨k,g⟩ := h
  have aux (m : Nat) (b : ∀ n, trial R n ≤ m) :
      ∃ N, ∀ n ≥ N, trial R n = trial R (n+1) := by
    induction m with
    | zero => exact ⟨0,fun n _ => Nat.le_antisymm (Nat.le_trans (b n) (Nat.zero_le _))
        (Nat.le_trans (b _) (Nat.zero_le _))⟩
    | succ m ih =>
      by_cases hit : ∃ N, trial R N = m+1
      · obtain ⟨N,a⟩ := hit
        refine ⟨N,fun n l => ?_⟩
        have := mono (R := R) N n l
        have := mono (R := R) n (n+1) (by omega)
        have := b (n+1)
        omega
      · exact ih (fun n => by
          have := b n
          have e : trial R n ≠ m+1 := fun z => hit ⟨n,z⟩
          omega)
  obtain ⟨N,a⟩ := aux k (bounded g)
  exact ⟨N,fun n l => by simp [blocks,a n l]⟩

theorem finds (h : Growth (blocks R) r) : ∃ k, ∀ j, R k j = true := by
  obtain ⟨N,b⟩ := h.eventually
  have fixed (n : Nat) (e : N ≤ n) : trial R n = trial R (n+1) := by
    have := b n e
    unfold blocks at this
    split at this <;> omega
  have constant (j : Nat) : trial R (N+j) = trial R N := by
    induction j with
    | zero => rfl
    | succ j ih => exact (fixed (N+j) (by omega)).symm.trans ih
  refine ⟨trial R N,fun j => ?_⟩
  have e := fixed (N+j) (by omega)
  rw [trial] at e
  split at e
  · rename_i good
    rw [← constant j]
    exact List.all_eq_true.mp good j (List.mem_range.mpr (by omega))
  · omega

theorem reduction (R : Nat → Nat → Bool) (r : Nat) :
    (graph (blocks R)).Solution r ↔ ∃ k, ∀ j, R k j = true :=
  ⟨fun h => finds (graph_iff.mp h).growth,
   fun h => (zero_iff.mpr (eventually_linear (stable h))).raise (Nat.zero_le r)⟩

theorem reduction_all (R : Nat → Nat → Bool) :
    (∃ r, Judgements (blocks R) r) ↔ ∃ k, ∀ j, R k j = true := by
  constructor
  · rintro ⟨r,h⟩
    exact (reduction R r).mp (graph_iff.mpr (judgement.mp h))
  · exact fun h => ⟨0,judgement.mpr (graph_iff.mp ((reduction R 0).mpr h))⟩

end TLCA12.Offset.Pattern.WalkRay
