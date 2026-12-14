import TLCA12.SpanTestActions

/-! One substitution raises the first time, the other lowers the second. They change disjoint blocks. -/
namespace TLCA12.Offset.SpanTest.Tree

variable {X Y Z : Type}

variable {w : Pair X} {A B C : Tree X} {p q : Path} {k l : Int} {M i j : Int}

variable {U V : Tree (Name X)}

def onFree (ρ : Action (Label X)) : Action (Name X)
  | .inl z => act freeName (ρ z)
  | .inr z => boundName z

def onBound (θ : Action (Label X)) : Action (Name X)
  | .inl z => freeName z
  | .inr z => act boundName (θ z)

theorem Eval.raise (v : Eval w M A i j U) :
    Eval w M A (i+1) j (act (onFree (advance w M)) U) := by
  induction v with
  | free c => exact c.advanceAt _
  | bind c => exact .bind c
  | base e h => exact .base (e.inward (by omega) (Int.le_refl _)) h
  | index e h => exact .index (e.inward (by omega) (Int.le_refl _)) h
  | @arrow _ i _ k _ _ _ _ e h _ _ a b =>
    rw [show i+k+1 = i+1+k by omega] at a b
    exact .arrow (e.inward (by omega) (Int.le_refl _)) h a b
  | @quant _ i _ k _ _ e h _ a =>
    rw [show i+k+1 = i+1+k by omega] at a
    exact .quant (e.inward (by omega) (Int.le_refl _)) h a

theorem Eval.lower (v : Eval w M A i j U) :
    Eval w M A i (j-1) (act (onBound (retreat w M)) U) := by
  induction v with
  | free c => exact .free c
  | bind c => exact c.retreatAt _
  | base e h => exact .base (e.inward (Int.le_refl _) (by omega)) h
  | index e h => exact .index (e.inward (Int.le_refl _) (by omega)) h
  | @arrow _ _ j k _ _ _ _ e h _ _ a b =>
    rw [show j+k-1 = j-1+k by omega] at a b
    exact .arrow (e.inward (Int.le_refl _) (by omega)) h a b
  | @quant _ _ j k _ _ e h _ a =>
    rw [show j+k-1 = j-1+k by omega] at a
    exact .quant (e.inward (Int.le_refl _) (by omega)) h a

end TLCA12.Offset.SpanTest.Tree
