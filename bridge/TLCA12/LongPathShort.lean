import TLCA12.ReturnPath

/-! A path can be restarted from a short source.  The bound counts only
the giving words; the terminal word is intentionally unrestricted. -/
namespace TLCA12.Offset.LongPath

open Scheme Return

theorem same_weight {X : Type} {D : Alphabet X}
    (weight : X → Nat) {s t : List X} (h : Same D s t) :
    (s.map weight).sum = (t.map weight).sum := by
  induction h with
  | refl => rfl
  | cons h ih => simp only [List.map_cons, List.sum_cons, ih]
  | swap =>
      simp only [List.map_cons, List.sum_cons]
      omega
  | trans h₁ h₂ ih₁ ih₂ => exact ih₁.trans ih₂

theorem short_weight {X E : Type} [DecidableEq X] {D : Alphabet X}
    {f g : E → List X} {s t : List X} {es : List E} {k : Nat}
    (weight : X → Nat)
    (bound : ∀ e, (List.map weight (f e)).sum ≤ k)
    (run : Path D f g es s t) :
    ∃ s' t', (s'.map weight).sum ≤ k * es.length ∧
      Path D f g es s' t' := by
  induction es generalizing s t with
  | nil =>
      exact ⟨[], [], by simp, .refl _⟩
  | cons e es ih =>
      obtain ⟨r, first, tail⟩ := run
      obtain ⟨a, b, ha, tailShort⟩ := ih tail
      obtain ⟨u, v, form⟩ := compress tail
      obtain ⟨z, ar, _⟩ := (form _ _).mp tailShort
      have uBound : (u.map weight).sum ≤ (a.map weight).sum := by
        have weights := same_weight weight ar
        simp only [List.map_append, List.sum_append] at weights
        omega
      obtain ⟨_, _, target⟩ := first
      obtain ⟨_, arTail, _⟩ := (form _ _).mp tail
      have compatible : Compatible D (g e) u :=
        overlap (target.symm.trans arTail)
      obtain ⟨p, x, y, eg, eu, apart⟩ := factor compatible
      have yBound : (y.map weight).sum ≤ (u.map weight).sum := by
        have weights := same_weight weight eu
        simp only [List.map_append, List.sum_append] at weights
        omega
      have first' : Replace D (f e) (g e)
          (f e ++ y) (g e ++ y) :=
        ⟨y, .refl _, .refl _⟩
      have middle : Same D (g e ++ y) (u ++ x) := by
        have commute : Same D ((p ++ x) ++ y) ((p ++ y) ++ x) := by
          simpa only [List.append_assoc] using (exchange apart).pre p
        exact (eg.post y).trans (commute.trans (eu.post x).symm)
      have tail' : Path D f g es (g e ++ y) (v ++ x) :=
        (form _ _).mpr ⟨x, middle, .refl _⟩
      refine ⟨f e ++ y, v ++ x, ?_, ⟨g e ++ y, first', tail'⟩⟩
      simp only [List.map_append, List.sum_append, List.length_cons]
      simp only [Nat.mul_add, Nat.mul_one]
      have fBound := bound e
      omega

private theorem units {X : Type} (s : List X) : (s.map (fun _ => 1 : X → Nat)).sum = s.length := by
  induction s with
  | nil => rfl
  | cons _ _ ih => simp only [List.map_cons,List.sum_cons,List.length_cons,ih,Nat.add_comm]

theorem same_length {X : Type} {D : Alphabet X}
    {s t : List X} (h : Same D s t) : s.length = t.length := by
  simpa only [units] using same_weight (fun _ => 1) h

theorem short {X E : Type} [DecidableEq X] {D : Alphabet X}
    {f g : E → List X} {s t : List X} {es : List E} {k : Nat}
    (bound : ∀ e, (f e).length ≤ k) (run : Path D f g es s t) :
    ∃ s' t', s'.length ≤ k * es.length ∧ Path D f g es s' t' := by
  simpa only [units] using short_weight (fun _ => 1) (k := k)
    (fun e => by rw [units]; exact bound e) run

end TLCA12.Offset.LongPath
