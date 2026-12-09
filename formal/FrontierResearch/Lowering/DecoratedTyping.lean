import FrontierResearch.Lowering.DecoratedSyntax

/-! Kinding infrastructure for the whole-derivation decoration.

The translated version of a proper type is a selector carrying two proper
types.  value reads the first component, while tag reads the second one.
The marker remains an ordinary type in the target kind context.
-/
namespace FrontierResearch.Lowering.Decorated

open Problem5 Problem5.Omega
open ProducersSyntax
open Finite

private def first : Ty :=
  .abs .star (.abs .star (.var 1))

private def second : Ty :=
  .abs .star (.abs .star (.var 0))

private theorem first_kind (d : List Kind) :
    HasKind d first selectorKind := by
  exact .abs (.abs (.var rfl))

private theorem second_kind (d : List Kind) :
    HasKind d second selectorKind := by
  exact .abs (.abs (.var rfl))

theorem pair_kind
    (ha : HasKind d a .star) (hb : HasKind d b .star) :
    HasKind d (pair a b) pairKind := by
  unfold pair
  exact .abs (.app (.app (.var rfl)
    (omega_rename ha (e := selectorKind :: d) (r := Nat.succ)
      (fun {_ _} h => by simp [h])))
    (omega_rename hb (e := selectorKind :: d) (r := Nat.succ)
      (fun {_ _} h => by simp [h])))

theorem value_kind (hp : HasKind d p pairKind) :
    HasKind d (value p) .star := by
  exact .app hp (first_kind d)

theorem tag_kind (hp : HasKind d p pairKind) :
    HasKind d (tag p) .star := by
  exact .app hp (second_kind d)

private theorem marker_rename_kind
    (hm : HasKind d marker .star) (q : Kind) :
    HasKind (q :: d) (marker.rename Nat.succ) .star :=
  omega_rename hm (e := q :: d) (r := Nat.succ)
    (fun {_ _} h => by simp [h])

theorem tr_kind (hm : HasKind (d.map liftKind ++ e) marker .star)
    (ht : HasKind d t k) :
    HasKind (d.map liftKind ++ e) (tr marker t) (liftKind k) := by
  induction ht generalizing e marker with
  | var h =>
      exact .var (by
        rw [List.getElem?_append]
        split
        · exact Finite.map_getElem? liftKind h
        · have hlt := (List.getElem?_eq_some_iff.mp h).1
          simp only [List.length_map] at *
          omega)
  | arr ha hb iha ihb =>
      unfold tr
      exact pair_kind
        (.arr (value_kind (iha hm)) (value_kind (ihb hm))) hm
  | all h ih =>
      unfold tr
      exact pair_kind
        (.all (value_kind (ih (e := e) (marker := marker.rename Nat.succ)
          (marker_rename_kind hm _)))) hm
  | abs h ih =>
      unfold tr
      exact .abs (ih (e := e) (marker := marker.rename Nat.succ)
        (marker_rename_kind hm _))
  | app hf ha ihf iha =>
      unfold tr
      exact .app (ihf hm) (iha hm)

end FrontierResearch.Lowering.Decorated
