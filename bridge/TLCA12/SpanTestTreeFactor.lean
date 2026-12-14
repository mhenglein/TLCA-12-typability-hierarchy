import TLCA12.SpanTestLimit

/-! Disjoint factorization of any two commuting first-order substitutions with a finite source alphabet. -/
namespace TLCA12.Offset.SpanTest.Tree

variable {X Y Z : Type}

structure Solution (w : Pair X) where
  f : X → Tree (Name X)
  h : X → Tree (Name X)
  ρ : Action (Label X)
  θ : Action (Label X)
  okF : ∀ x, Closed 0 (f x)
  okH : ∀ x, Closed 0 (h x)
  okρ : ∀ z, Closed 0 (ρ z)
  okθ : ∀ z, Closed 0 (θ z)
  supply : ∀ x, act h (w.s x) = act (onBound θ) (f x)
  receive : ∀ x, act h (w.t x) = act (onFree ρ) (f x)

theorem factor (w : Pair X) : Nonempty (Solution w) := by
  let P := fun x M => Eval w M (w.s x) 0 1 (act (atTime w M 0 1) (w.s x)) ∧
    Eval w M (w.t x) 0 1 (act (atTime w M 0 1) (w.t x))
  obtain ⟨M,c⟩ := Eventually.each w.xs P
    (fun x => (distribute w (w.s x) 0 1).both (distribute w (w.t x) 0 1))
  have g := c M (Int.le_refl _)
  refine ⟨⟨fun x => value w M (w.s x) 0 2,atTime w M 0 1,advance w M,retreat w M,
    fun x => (evaluates _ _ _ _ _).closed (w.left x),
    fun _ => (evaluates _ _ _ _ _).closed trivial,advance.ok _ _,retreat.ok _ _,?_,?_⟩⟩
  · intro x
    exact (g x (w.fin x)).1.agree (evaluates w M (w.s x) 0 2).lower
  · intro x
    have a := (evaluates w M (w.s x) 0 2).pass (Loc.swap w x)
    exact (g x (w.fin x)).2.agree a.raise

end TLCA12.Offset.SpanTest.Tree
