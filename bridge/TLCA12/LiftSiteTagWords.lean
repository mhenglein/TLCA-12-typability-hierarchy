import TLCA12.LiftSiteTag

/-! Compatibility for marked words first identifies the tag. Erasing
all tags sends adjacent independent swaps to independent swaps. -/
namespace TLCA12.Offset.LiftSite.Tags
open Scheme

variable {X J : Type} {D : Alphabet X}

private def dropTag : J ⊕ X → Option X
  | .inl _ => none
  | .inr a => some a

private theorem erase {u v : List (J ⊕ X)} (e : Same (alphabet J D) u v) :
    Same D (u.filterMap dropTag) (v.filterMap dropTag) := by
  induction e with
  | refl => exact .refl _
  | @cons u v a _ ih =>
    cases a with
    | inl _ => exact ih
    | inr _ => exact .cons ih
  | @swap a b u h =>
    cases a with
    | inl _ => exact (h trivial).elim
    | inr a =>
      cases b with
      | inl _ => exact (h trivial).elim
      | inr b => exact .swap h
  | trans _ _ ih jh => exact ih.trans jh

private theorem remove (j : J) (u : List X) : (word j u).filterMap dropTag = u := by
  suffices (u.map (Sum.inr (α := J))).filterMap dropTag = u from this
  induction u with
  | nil => rfl
  | cons a u ih => exact congrArg (List.cons a) ih

theorem unmark [DecidableEq X] [DecidableEq J] {j k : J} {u v : List X}
    (h : Compatible (alphabet J D) (word j u) (word k v)) :
    j = k ∧ Compatible D u v := by
  obtain ⟨a,b,e,_⟩ := Return.join h
  constructor
  · have eq := e.watch_eq (show (alphabet J D).dep (.inl j) (.inl k) from trivial)
    simp [watch,word] at eq
    exact eq.1
  · have f := erase e
    rw [List.filterMap_append,List.filterMap_append,remove,remove] at f
    exact Return.overlap f

end TLCA12.Offset.LiftSite.Tags
