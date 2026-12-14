import TLCA12.AperiodicMotion

/-! The bounded searches in Lemma 1 of Cassaigne, Ollinger and
Torres-Avilés. In relative coordinates a single induction proves
the four movements, including both last-zero assertions. -/
namespace TLCA12.Offset.Aperiodic.Smart
open Sym

private theorem both (C : Closed) (n : Nat) :
    (∀ {s x a y}, s ≠ z → C.D (push s x) z (zeros n (push a y)) →
      C.D (zeros (n+1) (push s x)) a y) ∧
    (∀ {s x y}, s ≠ z → C.P x z (zeros n (push s y)) →
      C.P (zeros (n+1) x) s y ∧ C.P (zeros n x) z (push s y)) := by
  induction n with
  | zero =>
    constructor
    · intro s x a y hs h
      exact C.p1 (C.dp hs (C.d0 h))
    · intro s x y hs h
      exact ⟨C.p2 (C.dp hs (C.p0 h)),h⟩
  | succ n ih =>
    constructor
    · intro s x a y hs h
      rw [zeros_succ] at h
      have back := ih.1 hs h
      have across := ih.1 (by decide : o ≠ z) (C.d0 back)
      have ret := (ih.2 (by decide : o ≠ z) (C.dp hs across)).1
      exact C.p1 ret
    · intro s x y hs h
      have across := ih.1 (by decide : t ≠ z) (C.p0 h)
      have ret := (ih.2 (by decide : t ≠ z) (C.dp hs across)).1
      obtain ⟨stop,last⟩ := ih.2 hs (C.p2 ret)
      exact ⟨by rw [zeros_succ (n+1)]; exact stop,by rw [zeros_succ]; exact last⟩

theorem searches (C : Closed) : Searches C :=
  ⟨fun n => (both C n).1,fun n => (both C n).2⟩

end TLCA12.Offset.Aperiodic.Smart
