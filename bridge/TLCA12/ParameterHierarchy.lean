import TLCA12.ParameterDepth

/-! A strict hierarchy of actual variable requests with one free
parameter and a uniform arity restriction. The separating depths
are specified by finite maxima, without computing these maxima. -/
namespace TLCA12.Offset.Pattern.Parameter.Arity
open FomegaCollapse Scheme SpanTest Mismatch
variable {V W Z K : List Kind} {i j k : Kind} {r n : Nat}

theorem Depth.cap (e : Depth r n) : 2^(n+1) ≤ Parity.states [U r] := by
  obtain ⟨_,_,_,_,_,_,_,h,p⟩ := (canonical _ _).mp e
  exact Parity.finite_delay (n := n) h (p _ _ List.mem_cons_self)

theorem Depth.base (e : Depth r n) (l : r ≤ 1) : n = 0 := by
  obtain ⟨j,_,w⟩ := e
  have h : 2^n ≤ 1 := family_lower l w
  cases n with
  | zero => rfl
  | succ n =>
    have a : 0 < 2^n := Nat.pow_pos (by decide)
    rw [Nat.pow_succ] at h
    omega

theorem Depth.next (e : Depth r n) (l : 1 ≤ r) : Depth (r+1) (n+1) := by
  by_cases h : 2 ≤ r
  · obtain ⟨T⟩ := table h
    apply (canonical _ _).mpr
    exact T.double (Nat.le_of_eq (U_order _))
      (((canonical _ _).mp e).raise (Nat.le_succ _))
  · have u := e.base (by omega)
    subst n
    exact ⟨bank .star 1,.one (.two .atom .atom),binary_family _ (by omega)⟩

/-- The depth threshold is a genuine maximum. -/
def Cut (r m : Nat) := ∀ n, Depth r n ↔ n ≤ m

theorem threshold (r : Nat) : ∃ m, Cut r m := by
  have take (k : Nat) : ∃ m, Depth r m ∧ ∀ n ≤ k, Depth r n → n ≤ m := by
    induction k with
    | zero => exact ⟨0,zero_depth r,fun _ u _ => u⟩
    | succ k ih =>
      by_cases p : Depth r (k+1)
      · exact ⟨k+1,p,fun _ u _ => u⟩
      · obtain ⟨m,v,w⟩ := ih
        refine ⟨m,v,?_⟩
        intro n h e
        have a : n ≠ k+1 := fun r => p (r ▸ e)
        exact w n (by omega) e
  obtain ⟨m,v,w⟩ := take (Parity.states [U r])
  refine ⟨m,fun n => ⟨fun h => w n ?_ h,v.down⟩⟩
  exact Nat.le_trans (Nat.le_succ n) (Nat.le_trans (room _) h.cap)

theorem strictly_increasing {m k : Nat} (l : 1 ≤ r)
    (a : Cut r m) (b : Cut (r+1) k) : m < k :=
  (b (m+1)).mp (((a m).mpr (Nat.le_refl _)).next l)

theorem strict_order (r : Nat) (l : 1 ≤ r) :
    ∃ n, 0 < n ∧ UseDepth (r+1) n ∧ ∀ k ≤ r, ¬ UseDepth k n := by
  obtain ⟨m,h⟩ := threshold r
  refine ⟨m+1,Nat.succ_pos _,(use_iff _ _).mpr (((h m).mpr (Nat.le_refl _)).next l),?_⟩
  intro k e a
  have z : Depth r (m+1) := Possible.raise ((use_iff _ _).mp a) e
  exact Nat.not_succ_le_self m ((h _).mp z)

end TLCA12.Offset.Pattern.Parameter.Arity
