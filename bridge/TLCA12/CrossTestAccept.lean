import TLCA12.CrossTestTypes

/-! The result at the left endpoint is a function whose domain is
the type of the right entry. Disjointness was used at the initial left entry. -/
namespace TLCA12.Offset.CrossTest
open FomegaCollapse Scheme Return WalkTest

variable {X V E : Type} {D : Alphabet X} {G : Diagram V E X}
  {s t : List X} {p : List E} {e : E} {v : V} {K : List Kind} {r : Nat}

variable {q h : List E} {w : List (E ⊕ E)} {f : E}

open PairShape.Probe
variable [DecidableEq E] {S : Action D 0 K} {T : Data E K}

open Fold

theorem leftType (g : Aligned G p q S T) (mem : h ∈ tails p) :
    Ranked 0 (ctx G p q T v) (first G p v h) (funTy (T.a h)) := by
  cases h with
  | nil =>
    rw [g.startA]
    exact (Fan.duplicate K 0).rename Nat.succ (by simp)
  | cons e h =>
    rw [first]
    split
    · rename_i l
      simp only [live,Bool.and_eq_true,decide_eq_true_eq] at l
      have old := getType (funFit g e) (position (tail mem))
        (Cyclic.leftType (rowFits (funFit g e) _) (rowFits (argFit g e) _) (getPort g l.1))
      rwa [g.nextA mem] at old
    · exact .lam unit_typed (g.fitA _)

theorem rightType (g : Aligned G p q S T) (mem : h ∈ tails q) :
    Ranked 0 (ctx G p q T v) (second G q v h) (out G T.c v h) := by
  cases h with
  | nil =>
    rw [out,live,ite_eq_left rfl,g.startC]
    exact (Fan.duplicate K 0).rename Nat.succ (by simp)
  | cons e h =>
    rw [second,entry,out]
    by_cases l : live G v (e::h)
    · rw [ite_eq_left l,ite_eq_left l]
      simp only [live,Bool.and_eq_true,decide_eq_true_eq] at l
      have old := getType (argFit g e) (position (tail mem))
        (Cyclic.rightType (rowFits (funFit g e) _) (rowFits (argFit g e) _) (getPort g l.1))
      rwa [supply,ite_eq_left l.2,g.nextC] at old
    · rw [ite_eq_right l,ite_eq_right l]
      exact unit_typed

theorem typing (g : Aligned G p q S T) (v : V) :
    Ranked 0 (ctx G p q T v) (pairTest G p q v) (output G p q T v) := by
  apply Cyclic.tripleType (rowType (fun h mem => leftType g mem))
    (rowType (fun h mem => rightType g mem))
  unfold meet
  split
  · rename_i both
    have f := leftType (v := v) g (head p)
    have x := rightType (v := v) g (head q)
    rw [g.finish] at f
    rw [out,ite_eq_left (Bool.and_eq_true_iff.mp both).2] at x
    exact .ap f x
  · exact unit_typed

theorem accept [DecidableEq X] (fin : FiniteInputs G) (dis : ¬ Roots D G p q) :
    Dual.Literal D r G (terms G p q) := by
  obtain ⟨K,S,T,g⟩ := make fin dis
  apply larger _ (Nat.zero_le _)
  refine ⟨K,S,output G p q T,input G p q T,fun v => (typing g v).fits,inputFit g,?_,link g⟩
  intro v x eq
  cases eq
  exact typing g v

end TLCA12.Offset.CrossTest
