import FrontierResearch.Lowering.FiniteClients
import FrontierResearch.Lowering.LocalSubstitution
import FrontierResearch.Lowering.Rigid
import FrontierResearch.Lowering.ObserverPairs

/-!
# One neutral high head with finitely many observation slots

`sub xs depth` replaces a block of `n` ordinary proper variables by one
neutral variable `H : (★ → ★) → ★`.  The variables in the block are mapped to
`H (xs i)`; variables before the block are unchanged and variables after it
are shifted over the one target declaration.  The inputs are represented by
closed first-order constructors, so they remain unchanged when the map is
lifted below a binder.

This file records the exact raw map and its scope laws first.  The map is
deliberately syntax-directed: no quotienting by conversion is hidden in its
definition.  The final reflection theorem is stated for the first-order
normal forms for which the neutral head gives a decidable syntactic decoder.
-/

namespace FrontierResearch
namespace Lowering
namespace ObservationSlots

open Problem5 Problem5.Omega
open ConversionCore ConversionNormal
open FiniteClients
open LocalSubstitution

abbrev unary : Kind := Rigid.unary
abbrev high : Kind := Rigid.high

/-! ## The raw map -/

/-- The map at depth zero.  The first `n` source variables are observations of
the target head; the remaining variables are shifted over that head. -/
def base (xs : Fin n → Ty) (i : Nat) : Ty :=
  if h : i < n then
    .app (.var 0) (xs ⟨i, h⟩)
  else
    .var (i - n + 1)

/-- Embed a block of `n` proper variables below `depth` local binders. -/
def sub (xs : Fin n → Ty) (depth : Nat) : Nat → Ty :=
  liftSubN depth (base xs)

theorem sub_at (xs : Fin n → Ty) (depth i : Nat) :
    sub xs depth (depth + i) = renameDepth depth (base xs i) := by
  exact liftSubN_at depth (base xs) i

theorem base_low (xs : Fin n → Ty) {i : Nat} (h : i < n) :
    base xs i = .app (.var 0) (xs ⟨i, h⟩) := by
  simp [base, h]

theorem base_tail (xs : Fin n → Ty) (i : Nat) :
    base xs (n + i) = .var (i + 1) := by
  simp only [base]
  split
  · rename_i h
    omega
  · congr 1
    omega

theorem sub_zero (xs : Fin n → Ty) : sub xs 0 = base xs := by
  rfl

theorem sub_local (xs : Fin n → Ty) {depth i : Nat} (h : i < depth) :
    sub xs depth i = .var i := by
  induction depth generalizing i with
  | zero => omega
  | succ depth ih =>
      cases i with
      | zero => rfl
      | succ i =>
          change (sub xs depth i).rename Nat.succ = .var (Nat.succ i)
          rw [ih (by omega)]
          rfl

theorem renameDepth_closed {t : Ty} (h : t.rename Nat.succ = t) (depth : Nat) :
    renameDepth depth t = t := by
  induction depth with
  | zero => rfl
  | succ depth ih =>
      simp only [renameDepth, ih, h]

theorem renameDepth_var_zero (depth : Nat) :
    renameDepth depth (.var 0) = .var depth := by
  induction depth with
  | zero => rfl
  | succ depth ih =>
      change (renameDepth depth (.var 0)).rename Nat.succ = .var (depth + 1)
      rw [ih]
      rfl

theorem renameDepth_app (depth : Nat) (a b : Ty) :
    renameDepth depth (.app a b) =
      .app (renameDepth depth a) (renameDepth depth b) := by
  induction depth with
  | zero => rfl
  | succ depth ih =>
      simp only [renameDepth, Ty.rename, ih]

theorem sub_slot (xs : Fin n → Ty)
    (hclosed : ∀ i, (xs i).rename Nat.succ = xs i)
    (depth : Nat) (i : Fin n) :
    sub xs depth (depth + i.val) = .app (.var depth) (xs i) := by
  rw [sub_at, base_low xs i.isLt, renameDepth_app, renameDepth_var_zero]
  rw [renameDepth_closed (hclosed i) depth]

theorem sub_tail (xs : Fin n → Ty) (depth i : Nat) :
    sub xs depth (depth + n + i) = .var (depth + 1 + i) := by
  rw [show depth + n + i = depth + (n + i) by omega, sub_at]
  rw [base_tail]
  induction depth with
  | zero =>
      change Ty.var (i + 1) = Ty.var (0 + 1 + i)
      congr 1
      omega
  | succ depth ih =>
      simp only [renameDepth]
      rw [ih]
      change Ty.var (Nat.succ (depth + 1 + i)) = Ty.var (depth + 1 + 1 + i)
      congr 1
      omega

/-! ## Closed inputs and binder lifting -/

theorem closed_rename {t : Ty} {k : Kind} (h : HasKind [] t k) :
    t.rename Nat.succ = t := by
  rw [← ConversionNormal.substVarRename]
  exact Shared.closed_omega_sub h _

theorem closed_renameDepth {t : Ty} {k : Kind} (h : HasKind [] t k) (depth : Nat) :
    renameDepth depth t = t :=
  renameDepth_closed (closed_rename h) depth

theorem lift_sub (xs : Fin n → Ty) (depth : Nat) :
    liftSub (sub xs depth) = sub xs (depth + 1) := by
  rfl

theorem lift_sub_closed (_hxs : ∀ i, HasKind [] (xs i) unary) (depth : Nat) :
    liftSub (sub xs depth) = sub xs (depth + 1) :=
  lift_sub xs depth

/-! ## Kinding -/

private theorem base_valid (xs : Fin n → Ty) (tail : List Kind)
    (hxs : ∀ i, HasKind [] (xs i) unary) :
    Valid (List.replicate n (.star : Kind) ++ tail)
      ([high] ++ tail) (base xs) := by
  intro i k hi
  by_cases h : i < n
  · have hk : k = .star := by
      simpa [List.getElem?_append, h] using hi.symm
    subst k
    rw [base_low xs h]
    have hk : HasKind ([high] ++ tail) (xs ⟨i, h⟩) unary := by
      simpa only [tyIdentity] using
        (LocalKinding.kind_subst (e := [high] ++ tail) (s := Ty.var)
          (hxs ⟨i, h⟩) (by simp))
    exact .app (.var rfl) hk
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt h)
    have hlookup : tail[j]? = some k := by
      simpa [List.getElem?_append] using hi
    rw [base_tail]
    exact .var (by simpa [List.getElem?_append] using hlookup)

private theorem lift_valid_prefix (ps source target : List Kind)
    (s : Nat → Ty)
    (h : ∀ {i j}, source[i]? = some j → HasKind target (s i) j) :
    ∀ {i j}, (ps ++ source)[i]? = some j →
      HasKind (ps ++ target) (liftSubN ps.length s i) j := by
  revert h
  induction ps with
  | nil =>
      intro h i j hi
      exact h hi
  | cons q ps ih =>
      intro h i j hi
      simpa [List.cons_append, liftSubN] using
        (LocalSubstitution.lift_valid (ih h) hi)

theorem valid (xs : Fin n → Ty) (tail : List Kind)
    (hxs : ∀ i, HasKind [] (xs i) unary)
    (depthPrefix : List Kind) :
    Valid (depthPrefix ++ List.replicate n (.star : Kind) ++ tail)
      (depthPrefix ++ [high] ++ tail) (sub xs depthPrefix.length) := by
  unfold sub
  intro i j hi
  have hi' :
      (depthPrefix ++ (List.replicate n (.star : Kind) ++ tail))[i]? = some j := by
    simpa [List.append_assoc] using hi
  simpa [List.append_assoc] using
    (lift_valid_prefix depthPrefix (List.replicate n (.star : Kind) ++ tail)
      ([high] ++ tail) (base xs) (base_valid xs tail hxs) (i := i) (j := j) hi')

theorem kind_sub (xs : Fin n → Ty) {d tail : List Kind} {t : Ty} {k : Kind}
    (hxs : ∀ i, HasKind [] (xs i) unary)
    (ht : HasKind (d ++ List.replicate n (.star : Kind) ++ tail) t k) :
    HasKind (d ++ [high] ++ tail) (t.subst (sub xs d.length)) k := by
  apply LocalKinding.kind_subst ht
  intro i j hi
  simpa [List.append_assoc] using (valid xs tail hxs d (i := i) (j := j) hi)

/-! ## A raw decoder -/

/-- Literal distinctness is the exact condition needed by the syntactic
decoder.  Conversion-distinct normal inputs imply this condition by
`ObserverPairs.same_normal`; the stronger conversion form is recorded below. -/
def PairwiseDistinct (xs : Fin n → Ty) : Prop :=
  ∀ ⦃i j : Fin n⦄, i ≠ j → xs i ≠ xs j

def slotIndex (xs : Fin n → Ty) (a : Ty) : Option (Fin n) :=
  (List.finRange n).find? (fun i => decide (xs i = a))

theorem slotIndex_eq (xs : Fin n → Ty) (hdistinct : PairwiseDistinct xs) (i : Fin n) :
    slotIndex xs (xs i) = some i := by
  have existsHit : (slotIndex xs (xs i)).isSome = true := by
    apply List.find?_isSome.mpr
    exact ⟨i, List.mem_finRange _, decide_eq_true rfl⟩
  obtain ⟨j, h⟩ := Option.isSome_iff_exists.mp existsHit
  have value : xs j = xs i :=
    of_decide_eq_true (List.find?_some (p := fun j => decide (xs j = xs i)) h)
  have same : j = i := by
    apply Fin.ext
    by_cases ne : j = i
    · exact congrArg Fin.val ne
    · exact False.elim (hdistinct ne value)
  simpa [same] using h

/-- Decode a target variable.  The one target head at `depth` has no source
variable counterpart; trailing variables are shifted back over the removed
block. -/
def decodeVar (n depth i : Nat) : Option Nat :=
  if i < depth then some i
  else if i = depth then none
  else some (i + n - 1)

theorem decodeVar_local {n depth i : Nat} (h : i < depth) :
    decodeVar n depth i = some i := by
  simp [decodeVar, h]

theorem decodeVar_head (n depth : Nat) : decodeVar n depth depth = none := by
  simp [decodeVar]

theorem decodeVar_tail (n depth i : Nat) :
    decodeVar n depth (depth + 1 + i) = some (depth + n + i) := by
  have hlt : ¬ depth + 1 + i < depth := by omega
  have hne : depth + 1 + i ≠ depth := by omega
  simp only [decodeVar, hlt, hne, ↓reduceIte]
  congr 1
  omega

/-- The decoder returns `none` on the distinguished bare head and otherwise
recurses through the actual Fω syntax.  At a head application it recognizes a
slot only when the argument is one of the supplied inputs. -/
def decode (xs : Fin n → Ty) (depth : Nat) : Ty → Option Ty
  | .var i => (decodeVar n depth i).map Ty.var
  | .arr a b => do
      let a' ← decode xs depth a
      let b' ← decode xs depth b
      pure (.arr a' b')
  | .all k b => (decode xs (depth + 1) b).map (.all k)
  | .abs k b => (decode xs (depth + 1) b).map (.abs k)
  | .app f a =>
      if f = .var depth then
        (slotIndex xs a).map (fun i => .var (depth + i.val))
      else do
        let f' ← decode xs depth f
        let a' ← decode xs depth a
        pure (.app f' a')

theorem sub_var_ne_head (xs : Fin n → Ty)
    (hclosed : ∀ i, (xs i).rename Nat.succ = xs i)
    (depth i : Nat) : sub xs depth i ≠ .var depth := by
  by_cases hi : i < depth
  · rw [sub_local xs hi]
    intro eq
    cases eq
    omega
  · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt hi)
    by_cases hr : r < n
    · rw [sub_slot xs hclosed depth ⟨r, hr⟩]
      intro eq
      cases eq
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt hr)
      rw [show depth + (n + j) = depth + n + j by omega, sub_tail xs depth j]
      intro eq
      injection eq with eq'
      omega

theorem sub_ne_head (xs : Fin n → Ty)
    (hclosed : ∀ i, (xs i).rename Nat.succ = xs i)
    (depth : Nat) (t : Ty) :
    t.subst (sub xs depth) ≠ .var depth := by
  cases t with
  | var i => exact sub_var_ne_head xs hclosed depth i
  | arr a b => simp [Ty.subst]
  | all k b => simp [Ty.subst]
  | abs k b => simp [Ty.subst]
  | app f a => simp [Ty.subst]

theorem decode_sub (xs : Fin n → Ty)
    (hclosed : ∀ i, (xs i).rename Nat.succ = xs i)
    (hdistinct : PairwiseDistinct xs) (depth : Nat) (t : Ty) :
    decode xs depth (t.subst (sub xs depth)) = some t := by
  induction t generalizing depth with
  | var i =>
      simp only [Ty.subst]
      by_cases hi : i < depth
      · rw [sub_local xs hi, decode, decodeVar_local hi]
        rfl
      · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt hi)
        by_cases hr : r < n
        · rw [sub_slot xs hclosed depth ⟨r, hr⟩]
          simp [decode, slotIndex_eq xs hdistinct ⟨r, hr⟩]
        · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt hr)
          rw [show depth + (n + j) = depth + n + j by omega,
            sub_tail xs depth j, decode, decodeVar_tail]
          rfl
  | arr a b iha ihb =>
      simp only [Ty.subst, decode]
      rw [iha depth, ihb depth]
      rfl
  | all k b ih =>
      simp only [Ty.subst]
      rw [lift_sub]
      simp only [decode]
      rw [ih (depth + 1)]
      rfl
  | abs k b ih =>
      simp only [Ty.subst]
      rw [lift_sub]
      simp only [decode]
      rw [ih (depth + 1)]
      rfl
  | app f a ihf iha =>
      simp only [Ty.subst, decode]
      rw [if_neg (sub_ne_head xs hclosed depth f), ihf depth, iha depth]
      rfl

/-! ## Normal forms and conversion reflection -/

theorem sub_value_normal (xs : Fin n → Ty)
    (hclosed : ∀ i, (xs i).rename Nat.succ = xs i)
    (hnormal : ∀ i, BetaNormal (xs i)) (depth i : Nat) :
    BetaNormal (sub xs depth i) ∧ NotAbs (sub xs depth i) := by
  by_cases hi : i < depth
  · rw [sub_local xs hi]
    exact ⟨.var, fun _ _ h => by cases h⟩
  · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt hi)
    by_cases hr : r < n
    · rw [sub_slot xs hclosed depth ⟨r, hr⟩]
      exact ⟨.app .var (hnormal ⟨r, hr⟩) (fun _ _ h => by cases h),
        fun _ _ h => by cases h⟩
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt hr)
      rw [show depth + (n + j) = depth + n + j by omega,
        sub_tail xs depth j]
      exact ⟨.var, fun _ _ h => by cases h⟩

theorem sub_normal {d tail : List Kind} {t : Ty} {k : Kind}
    (hclosed : ∀ i, (xs i).rename Nat.succ = xs i)
    (hnormal : ∀ i, BetaNormal (xs i))
    (ht : HasKind (d ++ List.replicate n (.star : Kind) ++ tail) t k)
    (hn : BetaNormal t) :
    BetaNormal (t.subst (sub xs d.length)) := by
  apply LocalSubstitution.normal_sub hn ht
  intro i j hi
  exact ⟨(sub_value_normal xs hclosed hnormal d.length i).1,
    fun _ => (sub_value_normal xs hclosed hnormal d.length i).2⟩

theorem sub_injective (xs : Fin n → Ty)
    (hclosed : ∀ i, (xs i).rename Nat.succ = xs i)
    (hdistinct : PairwiseDistinct xs) {a b : Ty} (depth : Nat)
    (eq : a.subst (sub xs depth) = b.subst (sub xs depth)) : a = b := by
  have decoded := congrArg (decode xs depth) eq
  rw [decode_sub xs hclosed hdistinct depth a,
    decode_sub xs hclosed hdistinct depth b] at decoded
  exact Option.some.inj decoded

theorem pairwise_of_conv_distinct (xs : Fin n → Ty)
    (hdistinct : ∀ ⦃i j : Fin n⦄, i ≠ j → ¬ Conv (xs i) (xs j)) :
    PairwiseDistinct xs := by
  intro i j ne eq
  apply hdistinct ne
  exact eq ▸ Conv.refl

theorem closed_inputs_of_kind (xs : Fin n → Ty)
    (hxs : ∀ i, HasKind [] (xs i) unary) :
    ∀ i, (xs i).rename Nat.succ = xs i := by
  intro i
  exact closed_rename (hxs i)

/-- Conversion reflection for arbitrary first-order bodies.  The source may
contain arrows, quantifiers, abstractions, and applications; it is not limited
to the proper-arrow-tree grammar.  We normalize each source endpoint, use the
raw decoder to compare the substituted normal forms, then replay the result
in F₁. -/
theorem reflect_conv {d tail : List Kind} {a b : Ty} {k : Kind}
    (xs : Fin n → Ty)
    (_hxs : ∀ i, HasKind [] (xs i) unary)
    (hclosed : ∀ i, (xs i).rename Nat.succ = xs i)
    (hnormal : ∀ i, BetaNormal (xs i))
    (hdistinct : PairwiseDistinct xs)
    (ha : F1.HasKind (d ++ List.replicate n (.star : Kind) ++ tail) a k)
    (hb : F1.HasKind (d ++ List.replicate n (.star : Kind) ++ tail) b k)
    (hconv : Conv (a.subst (sub xs d.length))
      (b.subst (sub xs d.length))) :
    F1.Conv (d ++ List.replicate n (.star : Kind) ++ tail) k a b := by
  let ka := ConversionKeys.key (F1.Embedding.hasKind_embed ha)
  let kb := ConversionKeys.key (F1.Embedding.hasKind_embed hb)
  have kaKind : HasKind (d ++ List.replicate n (.star : Kind) ++ tail) ka.val k :=
    LocalKinding.key_kind (F1.Embedding.hasKind_embed ha)
  have kbKind : HasKind (d ++ List.replicate n (.star : Kind) ++ tail) kb.val k :=
    LocalKinding.key_kind (F1.Embedding.hasKind_embed hb)
  have kaNormal := sub_normal hclosed hnormal kaKind ka.property.1
  have kbNormal := sub_normal hclosed hnormal kbKind kb.property.1
  have normalConv : Conv
      (ka.val.subst (sub xs d.length))
      (kb.val.subst (sub xs d.length)) := by
    exact (Rigid.raw_sub ka.property.2 (sub xs d.length)).sym.trans
      (hconv.trans (Rigid.raw_sub kb.property.2 (sub xs d.length)))
  have normalEq :
      ka.val.subst (sub xs d.length) = kb.val.subst (sub xs d.length) :=
    ObserverPairs.same_normal kaNormal kbNormal normalConv
  have sourceEq : ka.val = kb.val :=
    sub_injective xs hclosed hdistinct d.length normalEq
  have unrestricted : Conv a b :=
    ka.property.2.trans (sourceEq ▸ kb.property.2.sym)
  exact ConversionReflection.reflect_conv ha hb unrestricted

theorem reflect_conv_omega {d tail : List Kind} {a b : Ty} {k : Kind}
    (xs : Fin n → Ty)
    (_hxs : ∀ i, HasKind [] (xs i) unary)
    (hclosed : ∀ i, (xs i).rename Nat.succ = xs i)
    (hnormal : ∀ i, BetaNormal (xs i))
    (hdistinct : PairwiseDistinct xs)
    (ha : F1.HasKind (d ++ List.replicate n (.star : Kind) ++ tail) a k)
    (hb : F1.HasKind (d ++ List.replicate n (.star : Kind) ++ tail) b k)
    (hconv : Conv (a.subst (sub xs d.length))
      (b.subst (sub xs d.length))) :
    Conv a b :=
  F1.Embedding.conv_embed
    (reflect_conv xs _hxs hclosed hnormal hdistinct ha hb hconv)

def twoInputs : Fin 2 → Ty
  | ⟨0, _⟩ => .abs .star (.var 0)
  | ⟨1, _⟩ => .abs .star (.arr (.var 0) (.var 0))

theorem twoInputs_kind (i : Fin 2) : F1.HasKind [] (twoInputs i) unary := by
  cases i with
  | mk value bound =>
      have cases : value = 0 ∨ value = 1 := by omega
      rcases cases with rfl | rfl
      · exact .abs (.var rfl)
      · exact .abs (.arr (.var rfl) (.var rfl))

theorem twoInputs_closed (i : Fin 2) :
    (twoInputs i).rename Nat.succ = twoInputs i := by
  rw [← ConversionNormal.substVarRename]
  exact Shared.closed_omega_sub (F1.Embedding.hasKind_embed (twoInputs_kind i)) _

theorem twoInputs_omega_kind (i : Fin 2) : HasKind [] (twoInputs i) unary :=
  F1.Embedding.hasKind_embed (twoInputs_kind i)

theorem twoInputs_normal (i : Fin 2) : BetaNormal (twoInputs i) := by
  cases i with
  | mk value bound =>
      have cases : value = 0 ∨ value = 1 := by omega
      rcases cases with rfl | rfl
      · exact .abs .var
      · exact .abs (.arr .var .var)

theorem twoInputs_pairwise : PairwiseDistinct twoInputs := by
  intro i j ne eq
  cases i with
  | mk i hi =>
      cases j with
      | mk j hj =>
          have ci : i = 0 ∨ i = 1 := by omega
          have cj : j = 0 ∨ j = 1 := by omega
          rcases ci with rfl | rfl <;> rcases cj with rfl | rfl
          · exact False.elim (ne rfl)
          · simpa [twoInputs] using eq
          · simpa [twoInputs] using eq
          · exact False.elim (ne rfl)

theorem two_slot_reflect {d tail : List Kind} {a b : Ty} {k : Kind}
    (ha : F1.HasKind (d ++ List.replicate 2 (.star : Kind) ++ tail) a k)
    (hb : F1.HasKind (d ++ List.replicate 2 (.star : Kind) ++ tail) b k)
    (hconv : Conv (a.subst (sub twoInputs d.length))
      (b.subst (sub twoInputs d.length))) :
    F1.Conv (d ++ List.replicate 2 (.star : Kind) ++ tail) k a b := by
  exact reflect_conv twoInputs twoInputs_omega_kind twoInputs_closed
    twoInputs_normal twoInputs_pairwise ha hb hconv

theorem two_slot_zero :
    sub twoInputs 0 0 = .app (.var 0) (twoInputs ⟨0, by decide⟩) := by
  simpa using sub_slot (xs := twoInputs) twoInputs_closed 0 ⟨0, by decide⟩

theorem two_slot_one :
    sub twoInputs 0 1 = .app (.var 0) (twoInputs ⟨1, by decide⟩) := by
  simpa using sub_slot (xs := twoInputs) twoInputs_closed 0 ⟨1, by decide⟩

theorem two_tail :
    sub twoInputs 0 2 = .var 1 := by
  simpa using sub_tail (xs := twoInputs) 0 0

end ObservationSlots
end Lowering
end FrontierResearch
