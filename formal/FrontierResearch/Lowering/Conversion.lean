import FrontierResearch.Lowering.ConversionCore
import FrontierResearch.Problem5.F1.Embedding

/-! A finite slot map must respect beta equality at rigid-head applications.
We use Church–Rosser only to invert a conversion headed by a free variable.
No normalization or coverage assumption is imposed on the conversion path. -/

namespace FrontierResearch.Lowering.Conversion

open Problem5 Problem5.Omega ConversionCore

private theorem starVar {v : Ty} (h : Star (.var i) v) : v = .var i := by
  induction h with
  | refl => rfl
  | tail _ step ih => subst_vars; cases step; rfl

private theorem starRigid {v : Ty} (h : Star (.app (.var i) a) v) :
    ∃ b, v = .app (.var i) b ∧ Star a b := by
  induction h with
  | refl => exact ⟨_, rfl, .refl⟩
  | tail _ step ih =>
    obtain ⟨b, rfl, hab⟩ := ih
    cases step with
    | app hf hb => cases hf; exact ⟨_, rfl, .tail hab hb⟩

/-- Splitting a rigid application preserves its entire conversion class. -/
theorem rigid_iff {i : Nat} {a b : Ty} :
    Omega.Conv (.app (.var i) a) (.app (.var i) b) ↔ Omega.Conv a b := by
  constructor
  · intro h
    obtain ⟨w, ha, hb⟩ := convJoin h
    obtain ⟨x, rfl, hx⟩ := starRigid ha
    obtain ⟨y, eq, hy⟩ := starRigid hb
    cases eq
    exact .trans (starToConv hx) (.sym (starToConv hy))
  · intro h; exact .app .refl h

/-- Distinct ordinary type variables cannot be joined by constructor conversion. -/
theorem target_var_injective (h : F1.Conv d .star (.var i) (.var j)) : i = j := by
  obtain ⟨w, hi, hj⟩ := convJoin (F1.Embedding.conv_embed h)
  exact Ty.var.inj ((starVar hi).symm.trans (starVar hj))

/-- Necessary and sufficient for preservation on the observed rigid applications.
The slots may be shared. No converse requirement on different arguments is needed. -/
theorem slot_criterion {n h : Nat} (args : Fin n → Ty) (slot : Fin n → Nat)
    (vk : ∀ i, F1.HasKind d (.var (slot i)) .star) :
    (∀ i j, Omega.Conv (.app (.var h) (args i)) (.app (.var h) (args j)) →
      F1.Conv d .star (.var (slot i)) (.var (slot j))) ↔
    (∀ i j, Omega.Conv (args i) (args j) → slot i = slot j) := by
  constructor
  · intro preserve i j eq
    exact target_var_injective (preserve i j (rigid_iff.mpr eq))
  · intro same i j eq
    rw [same i j (rigid_iff.mp eq)]
    exact .refl (vk j)

def unary : Kind := .arr .star .star
def high : Kind := .arr unary .star
def identity : Ty := .abs .star (.var 0)
def expanded : Ty := .abs .star (.app identity (.var 0))

theorem identity_kind : F1.HasKind [] identity unary := .abs (.var rfl)
theorem expanded_kind : F1.HasKind [] expanded unary :=
  .abs (.app (.abs (.var rfl)) (.var rfl))

theorem different_spellings : identity ≠ expanded := by decide

theorem convertible_arguments : F1.Conv [] unary identity expanded :=
  .sym (.abs (.beta (.var rfl) (.var rfl) (.var rfl)))

/-- The source high variable is well-kinded, both observed closed arguments are
monomorphic, and the very same constructor conversion crosses their two uses. -/
theorem source_counterexample :
    Omega.HasKind [high] (.app (.var 0) identity) .star ∧
    Omega.HasKind [high] (.app (.var 0) expanded) .star ∧
    Omega.Conv (.app (.var 0) identity) (.app (.var 0) expanded) :=
  ⟨.app (.var rfl) (.abs (.var rfl)),
   .app (.var rfl) (.abs (.app (.abs (.var rfl)) (.var rfl))),
   rigid_iff.mpr (F1.Embedding.conv_embed convertible_arguments)⟩

theorem separate_fresh_slots_fail :
    ¬ F1.Conv [.star, .star] .star (.var 0) (.var 1) := by
  intro h
  exact Nat.zero_ne_one (target_var_injective h)

end FrontierResearch.Lowering.Conversion
