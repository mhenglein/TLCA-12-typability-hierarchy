import TLCA12.AperiodicZeros

/-! Escape from every finite collection of configurations. This is
a closure argument using the SMART searches. We need only a bound
on finite zero prefixes in front of a P state reading zero. -/
namespace TLCA12.Offset.Aperiodic.Smart
open Sym

variable {C : Closed} {B n : Nat} {s : Sym} {x y : Str}

private theorem one (hs : s ≠ z) (h : C.D (push s x) z (push z y)) :
    C.P (push s x) z (push o y) := by
  have a := C.dp hs (C.d0 h)
  have b := C.d0 (C.p1 a)
  have d := C.dp (by decide : o ≠ z) (C.d0 b)
  exact C.dp hs (C.p1 d)

private theorem no_marker (f : Searches C) (b : Bound C B)
    (hs : s ≠ z) (p : C.P (push s x) z (push o blank)) : False := by
  have all (k : Nat) : C.P (push s x) z (zeros k (push o blank)) := by
    induction k with
    | zero => exact p
    | succ k ih =>
      have a := (f.P k (by decide : o ≠ z) ih).1
      rw [expose] at a
      have c := C.d0 (C.p1 a)
      have d := f.D (k+1) (by decide : o ≠ z) c
      exact C.dp hs d
  exact Nat.lt_irrefl _ (b (by decide : o ≠ z) (all B))

private theorem no_blank_D (f : Searches C) (b : Bound C B)
    (hs : s ≠ z) (p : C.D (push s x) z blank) : False := by
  rw [expose] at p
  exact no_marker f b hs (one hs p)

private theorem no_blank_P (f : Searches C) (b : Bound C B)
    (p : C.P x z blank) : False := by
  rw [expose] at p
  exact no_blank_D f b (by decide : t ≠ z) (C.p0 p)

/-- From a D search against a nonzero boundary, reach a P
search with at least the same number of leading zeros. -/
theorem turn (f : Searches C) (b : Bound C B) (hs : s ≠ z)
    (h : C.D (push s x) z (zeros n y)) : ∃ u v, C.P u z (zeros n v) := by
  rcases first y with e|⟨m,r,v,hr,e⟩
  · rw [e,zeros_blank] at h
    exact (no_blank_D f b hs h).elim
  · rw [e,← zeros_add] at h
    have p := C.dp hr (f.D (n+m) hs h)
    exact ⟨_,zeros m (push s x),by rw [← zeros_add]; exact p⟩

/-- Any starting configuration eventually supplies a P state at zero. -/
theorem start (f : Searches C) (b : Bound C B)
    (h : C.P x s y ∨ C.D x s y) : ∃ u v, C.P u z v := by
  have a {u v : Str} {r : Sym} (p : C.D (push z u) r v) : ∃ u v, C.P u z v := by
    by_cases e : r = z
    · subst r
      exact turn (n := 0) f b (by decide : o ≠ z) (C.d0 p)
    · exact ⟨_,_,C.dp e p⟩
  have po {u v : Str} (p : C.P u o v) : ∃ u v, C.P u z v := by
    obtain ⟨c,w,rfl⟩ := split v
    exact a (C.p1 p)
  have any {u v : Str} {r : Sym} (p : C.P u r v) : ∃ u v, C.P u z v := by
    cases r with
    | z => exact ⟨_,_,p⟩
    | o => exact po p
    | t =>
      obtain ⟨c,w,rfl⟩ := split u
      cases c with
      | z => exact ⟨_,_,C.p2 p⟩
      | o => exact po (C.p2 p)
      | t => exact ⟨_,_,C.p2 (C.p2 p)⟩
  rcases h with h|h
  · exact any h
  obtain ⟨c,w,rfl⟩ := split x
  by_cases e : s = z
  · subst s
    by_cases k : c = z
    · subst c
      exact a h
    · exact turn (n := 0) f b k h
  · exact any (C.dp e h)

/-- At least n zeros behind, a zero at the head, a nonzero in front. -/
def Rear (C : Closed) (n : Nat) : Prop :=
  ∃ u s v, s ≠ z ∧ C.P (zeros n u) z (push s v)

private theorem cross (f : Searches C) (b : Bound C B) (n l : Nat)
    (p : C.P (zeros l x) z (zeros n y)) : n < B ∧ Rear C (n+l) := by
  rcases first y with e|⟨m,r,v,hr,e⟩
  · rw [e,zeros_blank] at p
    exact (no_blank_P f b p).elim
  · rw [e,← zeros_add] at p
    have hu := b hr p
    have a := (f.P (n+m) hr p).2
    rw [← zeros_add,show n+m+l = n+l+m by omega,zeros_add] at a
    exact ⟨by omega,_,_,_,hr,a⟩

theorem extend (f : Searches C) (b : Bound C B) (p : Rear C n) :
    n < B ∧ Rear C (n+1) := by
  obtain ⟨u,s,v,hs,h⟩ := p
  have a := C.p2 (C.dp hs (C.p0 h))
  cases s with
  | z => contradiction
  | t => exact cross (x := v) (y := u) f b n 1 (C.p2 a)
  | o =>
    obtain ⟨k,w,rfl⟩ := split v
    have d := C.p1 a
    have q : ∃ r t, C.P r z (zeros (n+1) t) := by
      by_cases e : k = z
      · subst k
        exact turn f b (by decide : o ≠ z) (C.d0 d)
      · exact ⟨_,u,C.dp e d⟩
    obtain ⟨r,t,k⟩ := q
    obtain ⟨lt,next⟩ := cross (x := r) f b (n+1) 0 k
    exact ⟨by omega,next⟩

theorem escape (f : Searches C) (b : Bound C B)
    (h : C.P x s y ∨ C.D x s y) : False := by
  obtain ⟨u,v,p⟩ := start f b h
  have all (i : Nat) : Rear C i := by
    induction i with
    | zero => exact (cross (x := u) (y := v) f b 0 0 p).2
    | succ i ih => exact (extend f b ih).2
  exact Nat.lt_irrefl B (extend f b (all B)).1

end TLCA12.Offset.Aperiodic.Smart
