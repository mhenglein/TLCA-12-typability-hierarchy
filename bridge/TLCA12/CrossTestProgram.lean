import TLCA12.CrossTestTable

/-! The left branch is a function. Its inactive entries ignore
their argument. The right branch and the final application are at
the same type by construction, independently of all word choices. -/
namespace TLCA12.Offset.CrossTest
open FomegaCollapse Scheme Return WalkTest

variable {X V E : Type} {D : Alphabet X} {G : Diagram V E X}
  {s t : List X} {p : List E} {e : E} {v : V} {K : List Kind} {r : Nat}

variable {q h : List E} {w : List (E ⊕ E)} {f : E}

open Fold
variable [DecidableEq E]

def ignore : Tm := .lam unit

def first (G : Diagram V E X) (p : List E) (v : V) : List E → Tm
  | [] => Fan.delta
  | e :: h =>
    if live G v (e :: h) then
      get ((tails p).idxOf h) (Cyclic.left (.var ((G.slots v).idxOf e)))
    else ignore

def second (G : Diagram V E X) (q : List E) := entry G (tails q)

def meet (G : Diagram V E X) (p q : List E) (v : V) :=
  if live G v p && live G v q then
    Tm.ap (first G p v p) (second G q v q)
  else unit

def pairTest (G : Diagram V E X) (p q : List E) (v : V) :=
  Cyclic.triple (rows (first G p v) (tails p)) (rows (second G q v) (tails q)) (meet G p q v)

def terms (G : Diagram V E X) (p q : List E) (v : V) := some (pairTest G p q v)

theorem unchanged {Y : Type} (G : Diagram V E X) (a b : E → List Y) (p q : List E) :
    terms (Diagram.mk G.slots G.src a b) p q = terms G p q := by
  let H := Diagram.mk G.slots G.src a b
  have eq : live H = live G := by
    funext v h
    induction h generalizing v with
    | nil => rfl
    | cons e h ih => rw [live,live,ih]
  have l : first H p = first G p := by
    funext v h
    cases h with
    | nil => rfl
    | cons e h => rw [first,first,eq]
  have r : second H q = second G q := by
    funext v h
    cases h with
    | nil => rfl
    | cons e h => simp only [second,entry,eq]; rfl
  change terms H p q = _
  funext v
  simp only [terms,pairTest,l,r,meet,eq]

theorem front (l : live G v h) (ne : h ≠ []) : Walk.Neutral (first G p v h) := by
  cases h with
  | nil => contradiction
  | cons e h =>
    rw [first,ite_eq_left l]
    exact getNeutral _ ⟨by simp [Cyclic.left,Tm.Normal],by simp [Cyclic.left]⟩

theorem clean (G : Diagram V E X) (ne : p ≠ []) (q : List E) (v : V) :
    (pairTest G p q v).Normal := by
  have l (h) : (first G p v h).Normal := by
    cases h with
    | nil => simp [first,Fan.delta,Tm.Normal]
    | cons e h =>
      by_cases use : live G v (e::h)
      · exact (front use (by simp)).1
      rw [first,ite_eq_right use]
      trivial
  have r (h) : (second G q v h).Normal := by
    cases h with
    | nil => simp [second,entry,Fan.delta,Tm.Normal]
    | cons e h =>
      by_cases use : live G v (e::h)
      · exact (neutral use (by simp)).1
      rw [second,entry,ite_eq_right use]
      trivial
  apply Cyclic.tripleNormal (rowNormal l _) (rowNormal r _)
  unfold meet
  split
  · rename_i both
    exact ⟨l _,r _,(front (p := p) (Bool.and_eq_true_iff.mp both).1 ne).2⟩
  · trivial

end TLCA12.Offset.CrossTest
