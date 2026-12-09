import FrontierResearch.Lowering.FiniteReadMulti
import FrontierResearch.Lowering.LocalMatch
import FrontierResearch.Lowering.TransportFamilyUses

/-! Recover a finite family of unary observations in its actual outer kind
context. Reading removes the high binder and the local ordinary binders
from each input. Rebuilding the original type rules out captured variables. -/
namespace FrontierResearch.Lowering.TransportFamilyRead

open Problem5 Problem5.Omega FiniteClients
open Finite (SlotExpr)
open ConversionNormal ConversionKeys LocalKinding TransportShape
open TransportFamily TransportFamilyUses

structure Family (d : List Kind) where
  inputs : List Ty
  kind : ∀ i, HasKind d (inputs.get i) Finite.unaryKind
  pattern : SlotExpr inputs

def Family.source (z : Family d) := scheme z.inputs.get z.pattern

private def mapInputs (f : Nat → Ty → Ty) (n : Nat) : Ty → Ty
  | .arr a b => .arr (mapInputs f n a) (mapInputs f n b)
  | .all .star b => .all .star (mapInputs f (n+1) b)
  | .app (.var i) a => .app (.var i) (f n a)
  | t => t

private def raiseInput (n : Nat) (a : Ty) := renameDepth n (a.rename Nat.succ)
private def lowerInput (n : Nat) (a : Ty) := (a.rename (fun i => i - n)).rename (fun i => i - 1)

private theorem lower_raise (n : Nat) (a : Ty) : lowerInput n (raiseInput n a) = a := by
  unfold lowerInput raiseInput
  rw [LocalMatch.unshift]
  exact LocalMatch.unshift 1 a

private theorem lower_body {xs : List Ty} (e : SlotExpr xs) (n : Nat) :
    mapInputs lowerInput n (body xs.get n e) = e.omega xs n := by
  induction e generalizing n with
  | slot i => exact congrArg (Ty.app (.var n)) (lower_raise n _)
  | arr _ _ ia ib => simp only [body, mapInputs, SlotExpr.omega, ia, ib]
  | all _ ih => exact congrArg (Ty.all .star) (ih _)

private theorem raise_body {xs : List Ty} (e : SlotExpr xs) (n : Nat) :
    mapInputs raiseInput n (e.omega xs n) = body xs.get n e := by
  induction e generalizing n with
  | slot i => rfl
  | arr _ _ ia ib => simp only [body, mapInputs, SlotExpr.omega, ia, ib]
  | all _ ih => exact congrArg (Ty.all .star) (ih _)

private def kindsOK (d : List Kind) (xs : List Ty) :=
  xs.all (fun a => ProducersReadback.infer d a == some Finite.unaryKind)

private theorem input_kind (h : kindsOK d xs = true) (i : Fin xs.length) :
    HasKind d (xs.get i) Finite.unaryKind :=
  ProducersReadback.infer_iff.mp (eq_of_beq (List.all_eq_true.mp h _ (xs.get_mem i)))

private def finish (d : List Kind) (xs : List Ty) (flat b : Ty) : Option (Family d) :=
  if hk : kindsOK d xs = true then
    match FiniteReadMulti.parse xs 0 flat with
    | some e => if body xs.get 0 e = b then some ⟨xs, input_kind hk, e⟩ else none
    | none => none
  else none

private def assemble (d : List Kind) (b : Ty) : Option (Family d) :=
  let flat := mapInputs lowerInput 0 b
  finish d (FiniteReadMulti.observations 0 flat).eraseDups flat b

def read (d : List Kind) : Ty → Option (Family d)
  | .all k b => if k = Finite.highKind then assemble d b else none
  | _ => none

theorem read_sound {a : Ty} (hit : read d a = some z) : a = z.source := by
  cases a with
  | all k b =>
    by_cases hk : k = Finite.highKind
    · subst k
      simp only [read, if_true, assemble, finish] at hit
      split at hit
      next =>
        split at hit
        next =>
          split at hit
          next eq => cases hit; exact congrArg (Ty.all _) eq.symm
          next => contradiction
        next => contradiction
      next => contradiction
    · simp [read, hk] at hit
  | var | abs | arr | app => contradiction

theorem read_family (z : Family d) : (read d z.source).isSome = true := by
  let b := body z.inputs.get 0 z.pattern
  let flat := z.pattern.omega z.inputs 0
  let xs := (FiniteReadMulti.observations 0 flat).eraseDups
  have hk : kindsOK d xs = true := by
    apply List.all_eq_true.mpr
    intro a ha
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp
      (FiniteReadMulti.observed_mem z.pattern 0 a (List.mem_eraseDups.mp ha))
    exact beq_iff_eq.mpr (ProducersReadback.infer_iff.mpr (z.kind i))
  obtain ⟨p, hp, ep⟩ := FiniteReadMulti.parse_covered xs z.pattern 0 (fun _ h => List.mem_eraseDups.mpr h)
  have rebuilt : body xs.get 0 p = b :=
    (raise_body p 0).symm.trans ((congrArg (mapInputs raiseInput 0) ep).trans (raise_body z.pattern 0))
  change (assemble d b).isSome = true
  have erase : mapInputs lowerInput 0 b = flat := lower_body z.pattern 0
  change FiniteReadMulti.parse xs 0 flat = some p at hp
  unfold assemble
  rw [erase]
  change (finish d xs flat b).isSome = true
  simp only [finish, hk, ↓reduceDIte, hp, rebuilt, ↓reduceIte, Option.isSome_some]

private theorem normal_raise (hn : BetaNormal t) (n : Nat) : BetaNormal (raiseInput n t) := by
  induction n with
  | zero => exact normalRename hn _
  | succ n ih => exact normalRename ih _

private theorem normal_body {xs : List Ty} (hn : ∀ i, BetaNormal (xs.get i)) (e : SlotExpr xs) (n : Nat) :
    BetaNormal (body xs.get n e) := by
  induction e generalizing n with
  | slot i => exact .app .var (normal_raise (hn i) n) (by intro _ _ eq; cases eq)
  | arr _ _ ia ib => exact .arr (ia n) (ib n)
  | all _ ih => exact .all (ih _)

private theorem normal_family (z : Family d) :
    ∃ w : Family d, Conv z.source w.source ∧ BetaNormal w.source := by
  let w : Family d := ⟨keys z.kind, key_kind_at z.kind, TransportBoundaryMap.relabel (column z.kind) z.pattern⟩
  refine ⟨w, .all (grouped_body z.pattern z.kind), .all (normal_body ?_ w.pattern 0)⟩
  intro i
  obtain ⟨j, eq⟩ := List.mem_ofFn.mp (List.mem_eraseDups.mp (show (keys z.kind).get i ∈ keys z.kind from List.get_mem _ _))
  exact eq ▸ (key (z.kind j)).property.1

def recover (h : HasKind d a .star) := read d (key h).val

/-- The type and its kind context determine whether it describes such
a family, including presentations with repeated, unused, or non-normal inputs. -/
theorem recover_iff (ha : HasKind d a .star) :
    (recover ha).isSome = true ↔ ∃ z : Family d, Conv a z.source := by
  constructor
  · intro yes
    cases hit : recover ha with
    | none => simp [hit] at yes
    | some z => exact ⟨z, (read_sound hit) ▸ (key ha).property.2⟩
  · rintro ⟨z, eq⟩
    obtain ⟨w, cw, nw⟩ := normal_family z
    unfold recover
    rw [key_of_normal ha nw (eq.trans cw)]
    exact read_family w

/-- Read the declaration before X is known. The two uses below supply no
input list, slot expression, or target typing. -/
theorem two_uses (R : Reader) (ha : HasKind (q :: d) a .star) (hit : recover ha = some z)
    (u w : Use d q) (hc : HasKind d c .star) :
    let v := z.inputs.get
    let e := z.pattern
    HasType d [] client (.arr (.all q a) (.arr (.arr (u.out v e) (.arr (w.out v e) c)) c)) ∧
      F1.HasType (d.map LocalProjection.cut) [] client (.arr (lowScheme z.inputs e)
        (.arr (.arr (translate R (u.kind z.kind e)) (.arr (translate R (w.kind z.kind e)) (translate R hc))) (translate R hc))) := by
  have pair := TransportFamilyUses.two_uses R u w z.pattern z.kind hc
  have eq : Conv a z.source := (read_sound hit) ▸ (key ha).property.2
  exact ⟨.conv pair.1 (.arr (.all eq.sym) .refl) (.arr (.all ha) (.arr (.arr (u.kind z.kind _) (.arr (w.kind z.kind _) hc)) hc)), pair.2⟩

/-- The observed input λY.X is under H and another ∀★. Both
occurrences refer to the outer X and yield exactly one open column. -/
def outerInput := Ty.all Finite.highKind (.all .star
  (.arr (.app (.var 1) (.abs .star (.var 3))) (.app (.var 1) (.abs .star (.var 3)))))

theorem outer_kind : HasKind [.star] outerInput .star := by
  have h : HasKind [.star, Finite.highKind, .star] (.app (.var 1) (.abs .star (.var 3))) .star :=
    .app (.var rfl) (.abs (.var rfl))
  exact .all (.all (.arr h h))

theorem reads_outer : (recover outer_kind).map Family.inputs = some [.abs .star (.var 1)] := by
  unfold recover
  rw [key_of_normal _ ((isNormal_iff _).mp rfl) .refl]
  rfl

/-- The inner ordinary binder A occurs in λY.A. The outer context even
has a variable of the same kind, so a kind check alone could accept it. -/
def innerInput := Ty.all Finite.highKind (.all .star (.app (.var 1) (.abs .star (.var 1))))

theorem inner_kind : HasKind [.star] innerInput .star := .all (.all (.app (.var rfl) (.abs (.var rfl))))

theorem rejects_inner : recover inner_kind = none := by
  unfold recover
  rw [key_of_normal _ ((isNormal_iff _).mp rfl) .refl]
  rfl

/-- The argument λY.H I refers to H itself, even though the surrounding
context also contains a constructor of that same high kind. -/
def selfInput := Ty.all Finite.highKind (.app (.var 0)
  (.abs .star (.app (.var 1) Finite.unaryIdentity)))

theorem self_kind : HasKind [Finite.highKind] selfInput .star :=
  .all (.app (.var rfl) (.abs (.app (.var rfl) (.abs (.var rfl)))))

theorem rejects_self : recover self_kind = none := by
  unfold recover
  rw [key_of_normal _ ((isNormal_iff _).mp rfl) .refl]
  rfl

end FrontierResearch.Lowering.TransportFamilyRead
