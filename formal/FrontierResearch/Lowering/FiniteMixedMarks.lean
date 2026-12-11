import FrontierResearch.Lowering.MonomorphicPoint
import FrontierResearch.Lowering.FiniteClients
import FrontierResearch.Lowering.LocalSubstitution
import FrontierResearch.Lowering.ObservationSlots
import FrontierResearch.Lowering.StateTransition

/-!
# Finite mixed markers

This file isolates the syntax-level part of the finite mixed observation.  A
family of closed unary arrow constructors is represented by its arrow trees.
The map keeps one open head at index zero, maps the following family slots to
fresh applications of that head, and shifts the tail over the resulting block.
The marker inverse is intentionally stated on raw syntax.  It is the part of
the argument that lets a later trace theorem recover all finite observations
from one fresh probe.
-/

namespace FrontierResearch
namespace Lowering
namespace FiniteMixedMarks

open Problem5 Problem5.Omega
open ConversionCore ConversionNormal
open MonomorphicObservation MonomorphicPoint
open FiniteClients

structure Family where
  trees : List Ty
  tree : ∀ t, t ∈ trees → ArrowTree t
  nodup : trees.Nodup

/-! The depth-zero map.  Index zero is the open `S`; the following indices are
the finite family slots, and the remaining indices are the untouched tail. -/
def base (v : Family) : Nat → Ty
  | 0 => .var 0
  | j + 1 =>
      match v.trees[j]? with
      | some t => .app (.var 0) (fillAt t (.var 1))
      | none => .var (j - v.trees.length + 2)

/-! Put the map below a prefix of local binders. -/
def mark (v : Family) (depth : Nat) : Nat → Ty :=
  liftSubN depth (base v)

theorem base_head (v : Family) : base v 0 = .var 0 := by
  rfl

theorem base_fixed (v : Family) {j : Nat} {t : Ty}
    (h : v.trees[j]? = some t) :
    base v (j + 1) = .app (.var 0) (fillAt t (.var 1)) := by
  simp [base, h]

theorem base_tail (v : Family) {j : Nat}
    (h : v.trees[j]? = none) :
    base v (j + 1) = .var (j - v.trees.length + 2) := by
  simp [base, h]

theorem mark_at (v : Family) (depth i : Nat) :
    mark v depth (depth + i) = renameDepth depth (base v i) := by
  exact liftSubN_at depth (base v) i

theorem renameDepth_var (depth i : Nat) :
    renameDepth depth (.var i) = .var (depth + i) := by
  induction depth with
  | zero => simp [renameDepth]
  | succ depth ih =>
      simp only [renameDepth, Ty.rename, ih]
      simp [Nat.succ_eq_add_one, Nat.add_assoc, Nat.add_comm]

private theorem fillAt_rename {t x : Ty} (ht : ArrowTree t) (r : Nat → Nat) :
    (fillAt t x).rename r = fillAt t (x.rename r) := by
  induction ht with
  | var => rfl
  | arr l rgt il ir =>
      change Ty.arr ((fillAt _ x).rename r) ((fillAt _ x).rename r) =
        Ty.arr (fillAt _ (x.rename r)) (fillAt _ (x.rename r))
      rw [il, ir]

private theorem renameDepth_fillAt {t x : Ty} (ht : ArrowTree t)
    (depth : Nat) :
    renameDepth depth (fillAt t x) = fillAt t (renameDepth depth x) := by
  induction depth with
  | zero => rfl
  | succ depth ih =>
      simp only [renameDepth]
      rw [ih, fillAt_rename ht]

theorem mark_head (v : Family) (depth : Nat) :
    mark v depth depth = .var depth := by
  simpa [Nat.add_zero, base_head, renameDepth_var] using (mark_at v depth 0)

theorem mark_fixed (v : Family) (depth j : Nat) {t : Ty}
    (h : v.trees[j]? = some t) :
    mark v depth (depth + (j + 1)) =
      .app (.var depth) (fillAt t (.var (depth + 1))) := by
  rw [mark_at, base_fixed v h, ObservationSlots.renameDepth_app]
  rw [renameDepth_var, renameDepth_fillAt (v.tree t (List.mem_of_getElem? h))]
  simp [renameDepth_var, Nat.add_assoc]

theorem mark_tail (v : Family) (depth j : Nat)
    (h : v.trees[j]? = none) :
    mark v depth (depth + (j + 1)) =
      .var (depth + (j - v.trees.length + 2)) := by
  rw [show depth + (j + 1) = depth + (j + 1) by rfl,
    mark_at, base_tail v h, renameDepth_var]

theorem lift_mark (v : Family) (depth : Nat) :
    liftSub (mark v depth) = mark v (depth + 1) := by
  rfl

/-! A direct syntactic test for a marker payload.  The starting index makes the
result usable as a de Bruijn variable in the original target context. -/
def findMarker (depth : Nat) : List Ty → Ty → Nat → Option Nat
  | [], _, _ => none
  | t :: ts, x, j =>
      if fillAt t (.var (depth + 1)) = x then some j
      else findMarker depth ts x (j + 1)

def decodeArg (v : Family) (depth : Nat) (x : Ty) : Option Nat :=
  findMarker depth v.trees x 0

def unmark (v : Family) (depth : Nat) : Ty → Ty
  | .var i =>
      if i < depth then .var i
      else if i = depth then .var i
      else if depth + 1 < i then
        .var (i + v.trees.length - 1)
      else .var i
  | .arr a b => .arr (unmark v depth a) (unmark v depth b)
  | .all k b => .all k (unmark v (depth + 1) b)
  | .abs k b => .abs k (unmark v (depth + 1) b)
  | .app f x =>
      match f, decodeArg v depth x with
      | .var i, some j =>
          if i = depth then .var (depth + 1 + j)
          else .app (unmark v depth f) (unmark v depth x)
      | _, _ => .app (unmark v depth f) (unmark v depth x)

private theorem renameDepth_injective (depth : Nat) :
    Function.Injective (renameDepth depth) := by
  induction depth with
  | zero => exact Function.injective_id
  | succ depth ih =>
      intro a b h
      apply ih
      have h' := congrArg (fun t => t.subst (oneSub Rigid.unitTy)) h
      change ((renameDepth depth a).rename Nat.succ).subst (oneSub Rigid.unitTy) =
        ((renameDepth depth b).rename Nat.succ).subst (oneSub Rigid.unitTy) at h'
      rw [StateTransition.drop_rename, StateTransition.drop_rename] at h'
      exact h'

private theorem base_ne_var_one (v : Family) (i : Nat) :
    base v i ≠ .var 1 := by
  cases i with
  | zero => simp [base]
  | succ j =>
      cases h : v.trees[j]? with
      | some t => simp [base, h]
      | none =>
          simp only [base, h]
          intro eq
          cases eq

private theorem mark_local (v : Family) {depth i : Nat} (h : i < depth) :
    mark v depth i = .var i := by
  induction depth generalizing i with
  | zero => omega
  | succ depth ih =>
      cases i with
      | zero => rfl
      | succ i =>
          change (mark v depth i).rename Nat.succ = .var (i + 1)
          rw [ih (by omega)]
          rfl

private theorem mark_ne_fresh (v : Family) (depth i : Nat) :
    mark v depth i ≠ .var (depth + 1) := by
  by_cases hi : i < depth
  · rw [mark_local v hi]
    intro eq
    cases eq
    omega
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt hi)
    cases j with
    | zero =>
        rw [show depth + 0 = depth by omega, mark_head]
        intro eq
        cases eq
    | succ j =>
        intro eq
        rw [mark_at] at eq
        have eq' : renameDepth depth (base v (j + 1)) =
            renameDepth depth (.var 1) := by
          rw [renameDepth_var]
          exact eq
        apply base_ne_var_one v (j + 1)
        apply renameDepth_injective depth
        exact eq'

private theorem base_shape (v : Family) (i : Nat) :
    (∃ n, base v i = .var n) ∨ (∃ f x, base v i = .app f x) := by
  cases i with
  | zero => exact Or.inl ⟨0, rfl⟩
  | succ j =>
      cases h : v.trees[j]? with
      | some t => exact Or.inr ⟨.var 0, fillAt t (.var 1), by simp [base, h]⟩
      | none => exact Or.inl ⟨j - v.trees.length + 2, by simp [base, h]⟩

private theorem rename_shape (depth : Nat) {t : Ty} :
    ((∃ n, t = .var n) ∨ (∃ f x, t = .app f x)) →
      ((∃ n, renameDepth depth t = .var n) ∨
        (∃ f x, renameDepth depth t = .app f x)) := by
  induction depth generalizing t with
  | zero => intro h; simpa [renameDepth] using h
  | succ depth ih =>
      intro h
      obtain h | h := ih h
      · left
        rcases h with ⟨n, hn⟩
        refine ⟨n + 1, ?_⟩
        simp [renameDepth, Ty.rename, hn]
      · right
        rcases h with ⟨f, x, hfx⟩
        refine ⟨f.rename Nat.succ, x.rename Nat.succ, ?_⟩
        simp [renameDepth, Ty.rename, hfx]

private theorem mark_shape (v : Family) (depth i : Nat) :
    (∃ n, mark v depth i = .var n) ∨
      (∃ f x, mark v depth i = .app f x) := by
  by_cases hi : i < depth
  · exact Or.inl ⟨i, mark_local v hi⟩
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt hi)
    rw [mark_at]
    obtain hs | hs := rename_shape depth (base_shape v j)
    · exact Or.inl hs
    · exact Or.inr hs

private theorem no_filled_subst (v : Family) (depth : Nat) {a t : Ty}
    (ht : ArrowTree t) :
    a.subst (mark v depth) ≠ fillAt t (.var (depth + 1)) := by
  induction a generalizing t with
  | var i =>
      cases ht with
      | var => exact mark_ne_fresh v depth i
      | arr l r =>
          intro eq
          change mark v depth i = Ty.arr _ _ at eq
          obtain hs | hs := mark_shape v depth i
          · rcases hs with ⟨n, hn⟩
            rw [hn] at eq
            cases eq
          · rcases hs with ⟨f, x, hfx⟩
            rw [hfx] at eq
            cases eq
  | arr a b ia ib =>
      cases ht with
      | var => intro eq; cases eq
      | arr l r =>
          intro eq
          change Ty.arr (a.subst (mark v depth)) (b.subst (mark v depth)) =
            Ty.arr (fillAt _ (.var (depth + 1))) (fillAt _ (.var (depth + 1))) at eq
          exact (ia l) (Ty.arr.inj eq |>.1)
  | all k b ih =>
      cases ht <;> simp [Ty.subst, fillAt, instantiate]
  | abs k b ih =>
      cases ht <;> simp [Ty.subst, fillAt, instantiate]
  | app f a ihf iha =>
      cases ht <;> simp [Ty.subst, fillAt, instantiate]

private theorem findMarker_aux (depth : Nat) :
    ∀ (ts : List Ty) (start : Nat),
      (∀ t, t ∈ ts → ArrowTree t) → ts.Nodup →
      ∀ {j t}, ts[j]? = some t →
        findMarker depth ts (fillAt t (.var (depth + 1))) start =
          some (start + j) := by
  intro ts
  induction ts with
  | nil =>
      intro start tree nodup j t h
      simp at h
  | cons u us ih =>
      intro start tree nodup j t h
      cases j with
      | zero =>
          have ht : t = u := by simpa using h.symm
          subst t
          simp [findMarker]
      | succ j =>
          have ht : us[j]? = some t := by simpa using h
          have hu : ArrowTree u := tree u (by simp)
          have htm : t ∈ us := List.mem_of_getElem? ht
          have htree : ArrowTree t := tree t (by simp [htm])
          have hne : u ≠ t := by
            intro same
            subst t
            exact (List.nodup_cons.mp nodup).1 htm
          have hfill : fillAt u (.var (depth + 1)) ≠
              fillAt t (.var (depth + 1)) := by
            intro same
            exact hne (fillAt_injective hu htree same)
          simp only [findMarker, hfill, ↓reduceIte]
          rw [ih (start + 1)
            (fun s hs => tree s (by simp [hs]))
            (List.nodup_cons.mp nodup).2 ht]
          congr 1
          omega

private theorem findMarker_at (v : Family) (depth : Nat) {j : Nat} {t : Ty}
    (h : v.trees[j]? = some t) :
    decodeArg v depth (fillAt t (.var (depth + 1))) = some j := by
  simpa [decodeArg] using
    (findMarker_aux depth v.trees 0 v.tree v.nodup h)

private theorem findMarker_sound (depth : Nat) :
    ∀ (ts : List Ty) (start j : Nat) (x : Ty),
      findMarker depth ts x start = some j →
      ∃ k t, ts[k]? = some t ∧ j = start + k ∧
        x = fillAt t (.var (depth + 1)) := by
  intro ts
  induction ts with
  | nil =>
      intro start j x h
      simp [findMarker] at h
  | cons u us ih =>
      intro start j x h
      simp only [findMarker] at h
      split at h
      · rename_i hit
        cases h
        refine ⟨0, u, rfl, by omega, hit.symm⟩
      · obtain ⟨k, t, hk, hj, hx⟩ := ih (start + 1) j x h
        refine ⟨k + 1, t, ?_, ?_, hx⟩
        · simpa using hk
        · omega

private theorem decodeArg_sound (v : Family) (depth j : Nat) (x : Ty)
    (h : decodeArg v depth x = some j) :
    ∃ t, v.trees[j]? = some t ∧ x = fillAt t (.var (depth + 1)) := by
  obtain ⟨k, t, hk, hj, hx⟩ :=
    findMarker_sound depth v.trees 0 j x (by simpa [decodeArg] using h)
  have : j = k := by simpa using hj
  subst k
  simpa using ⟨t, hk, hx⟩

private theorem decodeArg_subst_none (v : Family) (depth : Nat) (a : Ty) :
    decodeArg v depth (a.subst (mark v depth)) = none := by
  by_cases h : decodeArg v depth (a.subst (mark v depth)) = none
  · exact h
  · obtain ⟨j, hj⟩ := Option.ne_none_iff_exists.mp h
    obtain ⟨t, ht, hx⟩ := decodeArg_sound v depth j _ hj.symm
    exact (no_filled_subst v depth (v.tree t (List.mem_of_getElem? ht)) hx).elim

private theorem mark_eq_head_iff (v : Family) (depth i : Nat)
    (h : mark v depth i = .var depth) : i = depth := by
  by_cases hi : i < depth
  · rw [mark_local v hi] at h
    cases h
    omega
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt hi)
    cases j with
    | zero => rfl
    | succ j =>
        cases ht : v.trees[j]? with
        | some t =>
            rw [mark_fixed v depth j ht] at h
            cases h
        | none =>
            rw [mark_tail v depth j ht] at h
            have hj : v.trees.length ≤ j := List.getElem?_eq_none_iff.mp ht
            injection h with hindex
            omega

private theorem unmark_mark_var (v : Family) (depth i : Nat) :
    unmark v depth (mark v depth i) = .var i := by
  by_cases hi : i < depth
  · rw [mark_local v hi]
    simp [unmark, hi]
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt hi)
    cases j with
    | zero =>
        rw [show depth + 0 = depth by omega, mark_head]
        simp [unmark]
    | succ j =>
        cases h : v.trees[j]? with
        | some t =>
            rw [mark_fixed v depth j h]
            have hd := findMarker_at v depth h
            simp [unmark, hd]
            omega
        | none =>
            rw [mark_tail v depth j h]
            have hj : v.trees.length ≤ j := List.getElem?_eq_none_iff.mp h
            have hgt : depth + 1 < depth + (j - v.trees.length + 2) := by omega
            have hnot : ¬ depth + (j - v.trees.length + 2) < depth := by omega
            simp [unmark, hnot]
            omega

theorem unmark_mark (v : Family) (depth : Nat) (b : Ty) :
    unmark v depth (b.subst (mark v depth)) = b := by
  induction b generalizing depth with
  | var i => exact unmark_mark_var v depth i
  | arr a b ia ib =>
      simp only [Ty.subst, unmark, ia, ib]
  | all k b ih =>
      simp only [Ty.subst, unmark, lift_mark, ih]
  | abs k b ih =>
      simp only [Ty.subst, unmark, lift_mark, ih]
  | app f a ihf iha =>
      change unmark v depth
        (.app (f.subst (mark v depth)) (a.subst (mark v depth))) = .app f a
      cases f with
      | var i =>
          by_cases hi : i = depth
          · subst i
            have hf := unmark_mark_var v depth depth
            have ha := iha depth
            simp only [Ty.subst, hf, decodeArg_subst_none v depth a, unmark]
            simp [ha]
          · cases hmark : mark v depth i with
            | var n =>
                have hn : n ≠ depth := by
                  intro hn
                  have heq : mark v depth i = .var depth := by simpa [hmark, hn]
                  have hi' := mark_eq_head_iff v depth i heq
                  exact hi hi'
                have hf := ihf depth
                have hfd : unmark v depth (.var n) = .var i := by
                  simpa [Ty.subst, hmark] using hf
                have ha := iha depth
                cases hd : decodeArg v depth (a.subst (mark v depth)) with
                | none => simp [Ty.subst, hmark, unmark, hn, hfd, ha, hd]
                | some j => simp [Ty.subst, hmark, unmark, hn, hfd, ha, hd]
            | arr x y =>
                have hs := mark_shape v depth i
                rcases hs with ⟨n, hn⟩ | ⟨g, x, hx⟩
                · rw [hn] at hmark
                  cases hmark
                · rw [hx] at hmark
                  cases hmark
            | all q x =>
                have hs := mark_shape v depth i
                rcases hs with ⟨n, hn⟩ | ⟨g, x, hx⟩
                · rw [hn] at hmark
                  cases hmark
                · rw [hx] at hmark
                  cases hmark
            | abs q x =>
                have hs := mark_shape v depth i
                rcases hs with ⟨n, hn⟩ | ⟨g, x, hx⟩
                · rw [hn] at hmark
                  cases hmark
                · rw [hx] at hmark
                  cases hmark
            | app x y =>
                have hf := ihf depth
                have hfd : unmark v depth (.app x y) = .var i := by
                  simpa [Ty.subst, hmark] using hf
                have ha := iha depth
                simp only [Ty.subst, hmark, unmark, hfd, ha]
      | arr f g =>
          change
            (unmark v depth (Ty.arr (f.subst (mark v depth)) (g.subst (mark v depth)))).app
              (unmark v depth (a.subst (mark v depth))) = (Ty.arr f g).app a
          have hf : unmark v depth
              (Ty.arr (f.subst (mark v depth)) (g.subst (mark v depth))) = Ty.arr f g := by
            simpa [Ty.subst] using ihf depth
          rw [hf, iha depth]
      | all q f =>
          change
            (unmark v depth (Ty.all q (f.subst (liftSub (mark v depth))))).app
              (unmark v depth (a.subst (mark v depth))) = (Ty.all q f).app a
          have hf : unmark v depth
              (Ty.all q (f.subst (liftSub (mark v depth)))) = Ty.all q f := by
            simpa [Ty.subst] using ihf depth
          rw [hf, iha depth]
      | abs q f =>
          change
            (unmark v depth (Ty.abs q (f.subst (liftSub (mark v depth))))).app
              (unmark v depth (a.subst (mark v depth))) = (Ty.abs q f).app a
          have hf : unmark v depth
              (Ty.abs q (f.subst (liftSub (mark v depth)))) = Ty.abs q f := by
            simpa [Ty.subst] using ihf depth
          rw [hf, iha depth]
      | app f g =>
          change
            (unmark v depth (Ty.app (f.subst (mark v depth)) (g.subst (mark v depth)))).app
              (unmark v depth (a.subst (mark v depth))) = (Ty.app f g).app a
          have hf : unmark v depth
              (Ty.app (f.subst (mark v depth)) (g.subst (mark v depth))) = Ty.app f g := by
            simpa [Ty.subst] using ihf depth
          rw [hf, iha depth]

private theorem mark_normal (v : Family) (depth i : Nat) :
    BetaNormal (mark v depth i) := by
  by_cases hi : i < depth
  · rw [mark_local v hi]
    exact .var
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt hi)
    cases j with
    | zero =>
        rw [show depth + 0 = depth by omega, mark_head]
        exact .var
    | succ j =>
        cases h : v.trees[j]? with
        | some t =>
            rw [mark_fixed v depth j h]
            exact .app .var
              (fillAt_normal (v.tree t (List.mem_of_getElem? h)) .var)
              (by intro q b bad; cases bad)
        | none =>
            rw [mark_tail v depth j h]
            exact .var

private theorem mark_notAbs (v : Family) (depth i : Nat) :
    ∀ q b, mark v depth i ≠ .abs q b := by
  by_cases hi : i < depth
  · rw [mark_local v hi]
    intro q b h
    cases h
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt hi)
    cases j with
    | zero =>
        rw [show depth + 0 = depth by omega, mark_head]
        intro q b h
        cases h
    | succ j =>
        cases h : v.trees[j]? with
        | some t =>
            rw [mark_fixed v depth j h]
            intro q b h
            cases h
        | none =>
            rw [mark_tail v depth j h]
            intro q b h
            cases h

/-- Substitution by the finite mixed marker map preserves beta normality.
The non-abstraction side condition is discharged because every image is a
variable or a neutral application with a variable head. -/
theorem normal_mark (v : Family) {ctx : List Kind} {b : Ty} {k : Kind} {depth : Nat}
    (hk : HasKind ctx b k) (hn : BetaNormal b) :
    BetaNormal (b.subst (mark v depth)) := by
  apply LocalSubstitution.normal_sub hn hk
  intro i j _
  exact ⟨mark_normal v depth i, fun _ => mark_notAbs v depth i⟩

/-! The empty family exercises the zero-slot boundary.  The same declarations
also apply at every binder depth, so this is a compact checked sanity client. -/
def emptyFamily : Family where
  trees := []
  tree := by simp
  nodup := by simp

example (depth : Nat) : mark emptyFamily depth depth = .var depth :=
  mark_head emptyFamily depth

example (depth : Nat) (b : Ty) :
    unmark emptyFamily depth (b.subst (mark emptyFamily depth)) = b :=
  unmark_mark emptyFamily depth b

end FiniteMixedMarks
end Lowering
end FrontierResearch
