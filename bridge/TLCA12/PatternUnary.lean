import TLCA12.PatternSize

/-! Substituting a single finite type is injective on arrow trees
over one fixed hole. -/
namespace TLCA12.Offset.Pattern
open FomegaCollapse Scheme SpanTest
variable {V X : Type} {K W : List Kind} {i : Kind} {xs : List V}
namespace Pairs
variable {ps : Pairs X} {r : Nat} {a b : Form X}
namespace Unary
variable {x : X} {U W' : Ty K}

def Only (x : X) : Form X → Prop
  | .hole y => x = y
  | .arr l m => Only x l ∧ Only x m

def plug (c : Form X) : Form X → Form X
  | .hole _ => c
  | .arr l m => .arr (plug c l) (plug c m)

def atType (U : Ty K) (a : Form X) := a.read (fun _ => U)

theorem retains {c : Form X} (h : Only x c) (a : Form X) : Only x (plug c a) := by
  induction a with
  | hole _ => exact h
  | arr _ _ i j => exact ⟨i,j⟩

theorem comp (U : Ty K) (a c : Form X) :
    atType (atType U c) a = atType U (plug c a) := by
  induction a with
  | hole _ => rfl
  | arr a b i j =>
    change Con.arr (atType _ a) (atType _ b) = Con.arr (atType _ _) (atType _ _)
    rw [i,j]

open Spine

theorem tall (U : Ty K) (a : Form X) : height U ≤ height (atType U a) := by
  induction a with
  | hole _ => exact Nat.le_refl _
  | arr a b i _ =>
    change _ ≤ height (Con.arr (atType U a) (atType U b))
    rw [height]
    omega

theorem smaller (U : Ty K) (a b : Form X) : U ≠ Con.arr (atType U a) (atType U b) := by
  intro h
  have e := congrArg height h
  rw [height] at e
  have := tall U a
  omega

theorem inject (p : Only x a) (q : Only x b) (e : atType U a = atType U b) : a = b := by
  induction a generalizing b with
  | hole y =>
    cases b with
    | hole z => exact congrArg Form.hole (Eq.trans (Eq.symm p) q)
    | arr l m => exact (smaller U l m e).elim
  | arr l m i j =>
    cases b with
    | hole _ => exact (smaller U l m e.symm).elim
    | arr c d =>
      obtain ⟨u,v⟩ := Con.arr.inj e
      rw [i p.1 q.1 u,j p.2 q.2 v]

theorem comparable (p : Only x a) (q : Only x b) (e : atType U a = atType W' b) :
    (∃ c : Form X, Only x c ∧ U = atType W' c) ∨ (∃ c : Form X, Only x c ∧ W' = atType U c) := by
  induction a generalizing b with
  | hole _ => exact Or.inl ⟨b,q,e⟩
  | arr l m i _ =>
    cases b with
    | hole _ => exact Or.inr ⟨_,p,e.symm⟩
    | arr c d => exact i (b := c) p.1 q.1 (Con.arr.inj e).1

end Unary

end Pairs
end TLCA12.Offset.Pattern
