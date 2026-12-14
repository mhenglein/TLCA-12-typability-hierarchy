import TLCA12.SpanTestWindow

/-! Composition and cancellation of delayed containments. -/
namespace TLCA12.Offset.SpanTest.Tree

variable {X Y Z : Type}

variable {w : Pair X} {A B C : Tree X} {p q : Path} {k l : Int}

theorem Loc.add (h : Loc w A k p B) (g : Loc w B l q C) :
    Loc w A (k+l) (p ++ q) C := by
  obtain ⟨m,u⟩ := h
  obtain ⟨n,v⟩ := g
  refine ⟨max m (max (n+k) (n-k)),fun i j a b => ?_⟩
  rw [show i-(k+l) = i-k-l by omega,show j+(k+l) = j+k+l by omega]
  exact (u i j (by omega) (by omega)).join (v _ _ (by omega) (by omega))

theorem Loc.drop (h : Loc w A k p B) (g : Loc w A l (p ++ q) C) :
    Loc w B (l-k) q C := by
  obtain ⟨m,u⟩ := h
  obtain ⟨n,v⟩ := g
  refine ⟨max (max m n + k) (max m n - k),fun i j a b => ?_⟩
  have d := (u (i+k) (j-k) (by omega) (by omega)).drop
    (v _ _ (by omega) (by omega))
  rw [show i+k-k = i by omega,show j-k+k = j by omega,
    show i+k-l = i-(l-k) by omega,show j-k+l = j+(l-k) by omega] at d
  exact d

theorem Loc.trans (h : Same w A k B) (g : Same w B l C) : Same w A (k+l) C :=
  h.add g

theorem Loc.refl (w : Pair X) (A : Tree X) : Same w A 0 A := At.loc w .root

theorem Loc.symm (h : Same w A k B) : Same w B (-k) A := by
  simpa using h.drop (q := []) (Loc.refl w A)

theorem Loc.neZero (h : Loc w A k p A) (a : p ≠ []) : k ≠ 0 := by
  intro e
  subst k
  obtain ⟨n,f⟩ := h
  have h := (f n n (Int.le_refl _) (Int.le_refl _)).strict a
  simp at h

theorem Loc.swap (w : Pair X) (x : X) : Same w (w.s x) (-1) (w.t x) := by
  apply Loc.make (i := 0) (j := 1) (by decide) (by decide) (by decide) (by decide)
  change At (act w.t (w.s x)) [] (act w.s (w.t x))
  have e : act w.t (w.s x) = act w.s (w.t x) := w.comm (leaf x)
  rw [e]
  exact .root

end TLCA12.Offset.SpanTest.Tree
