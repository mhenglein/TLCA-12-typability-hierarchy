import FrontierResearch.Lowering.Decorated

/-! Kinding infrastructure for the whole-derivation decoration.

The translated version of a proper type is a selector carrying two proper
types.  value reads the first component, while tag reads the second one.
The marker remains an ordinary type in the target kind context.
-/
namespace FrontierResearch.Lowering.DecoratedTyping

open Problem5 Problem5.Omega
open Decorated ProducersSyntax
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

private theorem first_rename (r : Nat → Nat) :
    (Ty.abs .star (Ty.abs .star (.var 1))).rename r =
      Ty.abs .star (Ty.abs .star (.var 1)) := by
  rfl

private theorem value_rename (p : Ty) (r : Nat → Nat) :
    (value p).rename r = value (p.rename r) := by
  unfold value
  rfl

private theorem marker_shift {d e : List Kind}
    (hm : HasKind (d.map liftKind ++ e) marker .star) (q : Kind) :
    HasKind (liftKind q :: d.map liftKind ++ e)
      (marker.rename Nat.succ) .star :=
  omega_rename hm (e := liftKind q :: d.map liftKind ++ e) (r := Nat.succ)
    (fun {_ _} h => by simp [h])

private theorem target_rename (marker t : Ty) (r : Nat → Nat) :
    (value (tr marker t)).rename r =
      value (tr (marker.rename r) (t.rename r)) := by
  unfold value
  simp only [Ty.rename]
  rw [tr_rename]
  rfl

private theorem value_instantiate (body arg : Ty) :
    instantiate (value body) arg = value (instantiate body arg) := by
  unfold instantiate value
  simp only [Ty.subst, liftSub]
  rfl

private theorem target_kind
    (hm : HasKind (d.map liftKind ++ e) marker .star)
    (ht : HasKind d t .star) :
    HasKind (d.map liftKind ++ e) (value (tr marker t)) .star :=
  value_kind (tr_kind hm ht)

theorem tr_typing (h : HasType d g m a)
    (hm : HasKind (d.map liftKind ++ e) marker .star) :
    HasType (d.map liftKind ++ e)
      (g.map (fun t => value (tr marker t))) m
      (value (tr marker a)) := by
  induction h generalizing e marker with
  | var look hk =>
      exact HasType.var (Finite.map_getElem? _ look) (target_kind hm hk)
  | lam ha body ih =>
      have typed := HasType.lam (target_kind hm ha) (by
        simpa only [List.map_cons] using ih hm)
      exact HasType.conv typed (value_pair _ _).sym
        (target_kind hm (.arr ha (LocalKinding.proper body)))
  | app hf hu ihf ihu =>
      have fn := ihf hm
      have arg := ihu hm
      cases LocalKinding.proper hf with
      | arr hfa hfb =>
        have arrow := HasType.conv fn (value_pair _ _)
          (HasKind.arr (target_kind hm hfa) (target_kind hm hfb))
        exact HasType.app arrow arg
  | gen body ih =>
      have translated := ih (e := e) (marker := marker.rename Nat.succ)
        (marker_shift hm _)
      have bodykind := target_kind (marker_shift hm _)
        (LocalKinding.proper body)
      refine HasType.conv ?_ (value_pair _ _).sym
        (target_kind hm (.all (LocalKinding.proper body)))
      apply HasType.gen
      simpa only [List.map_cons, List.cons_append, List.map_map,
        Function.comp_def, target_rename] using translated
  | inst body ha ih =>
      have translated := ih hm
      have arg := tr_kind hm ha
      cases LocalKinding.proper body with
      | all bodykind =>
        have translated_body := target_kind (marker_shift hm _) bodykind
        change HasType _ _ _ (value (pair _ marker)) at translated
        have result := HasType.inst
          (HasType.conv translated (value_pair _ _)
            (.all translated_body)) arg
        rw [value_instantiate, tr_instantiate] at result
        exact result
  | conv body cv hk ih =>
      exact HasType.conv (ih hm) (Conv.app (tr_conv marker cv) .refl)
        (target_kind hm hk)

end FrontierResearch.Lowering.DecoratedTyping
