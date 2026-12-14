import TLCA12.CrossTestProgram

/-! A single instance reveals every feasible stored history shorter
than the current bound. It covers both fields, even at a shared input. -/
namespace TLCA12.Offset.CrossTest
open FomegaCollapse Scheme Return WalkTest

variable {X V E : Type} {D : Alphabet X} {G : Diagram V E X}
  {s t : List X} {p : List E} {e : E} {v : V} {K : List Kind} {r : Nat}

variable {q h : List E} {w : List (E ⊕ E)} {f : E}

variable [DecidableEq E] {n : Nat} {x : Tm} {σ : Nat → Tm}

def Hits (D : Alphabet X) (G : Diagram V E X) (v : V) (t : List X) (n : Nat)
    (p : List E) (x : Tm) :=
  ∀ h ∈ tails p, h.length < n → live G v h → ends D G h t →
    Steps (get ((tails p).idxOf h) x) Fan.delta

def Observe (D : Alphabet X) (G : Diagram V E X) (p q : List E)
    (v : V) (t : List X) (n : Nat) (x : Tm) :=
  Hits D G v t n p (Cyclic.left x) ∧ Hits D G v t n q (Cyclic.right x)

def Ready (D : Alphabet X) (G : Diagram V E X) (p q : List E)
    (e : E) (t : List X) (n : Nat) (x : Tm) :=
  ∀ w, Same D t (G.take e ++ w) → Observe D G p q (G.src e) (G.give e ++ w) n x

def Feeds (D : Alphabet X) (G : Diagram V E X) (p q : List E)
    (v : V) (t : List X) (n : Nat) (σ : Nat → Tm) :=
  ∀ e ∈ G.slots v, Ready D G p q e t n (σ ((G.slots v).idxOf e))

theorem leftRead (feed : Feeds D G p q v t n σ) (hp : h ∈ tails p)
    (small : h.length ≤ n) (l : live G v h) (end' : ends D G h t) :
    Steps ((first G p v h).sub σ) Fan.delta := by
  cases h with
  | nil => exact .refl _
  | cons e h =>
    rw [first,ite_eq_left l,getSub]
    simp only [live,Bool.and_eq_true,decide_eq_true_eq] at l
    obtain ⟨m,first,w,prev,out⟩ := WalkTest.extend.mp end'
    exact (feed e l.1 w out).1 _ (tail hp) small l.2 (changeEnd first prev)

theorem rightRead (feed : Feeds D G p q v t n σ) (hq : h ∈ tails q)
    (small : h.length ≤ n) (l : live G v h) (end' : ends D G h t) :
    Steps ((second G q v h).sub σ) Fan.delta := by
  cases h with
  | nil => exact .refl _
  | cons e h =>
    rw [second,entry,ite_eq_left l,getSub]
    simp only [live,Bool.and_eq_true,decide_eq_true_eq] at l
    obtain ⟨m,first,w,prev,out⟩ := WalkTest.extend.mp end'
    exact (feed e l.1 w out).2 _ (tail hq) small l.2 (changeEnd first prev)

theorem observe (feed : Feeds D G p q v t n σ) :
    Observe D G p q v t (n+1) ((pairTest G p q v).sub σ) := by
  rw [pairTest,Cyclic.tripleCut]
  constructor
  · intro h hp lt l g
    exact (getSteps _ (Cyclic.leftSteps ..)).trans
      ((readRow (position hp) _ _).trans (leftRead feed hp (Nat.le_of_lt_succ lt) l g))
  · intro h hq lt l g
    exact (getSteps _ (Cyclic.rightSteps ..)).trans
      ((readRow (position hq) _ _).trans (rightRead feed hq (Nat.le_of_lt_succ lt) l g))

end TLCA12.Offset.CrossTest
