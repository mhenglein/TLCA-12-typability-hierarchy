import FrontierResearch.Lowering.LocalKinding

/-! Represent each proper type by a type-level pair. Term typing reads the
first field. Arrows and universals record a chosen proper type in the second. -/
namespace FrontierResearch.Lowering.Decorated

open Problem5 Problem5.Omega
open ConversionCore

abbrev selectorKind : Kind := .arr .star (.arr .star .star)
abbrev pairKind : Kind := .arr selectorKind .star

def liftKind : Kind → Kind
  | .star => pairKind
  | .arr k j => .arr (liftKind k) (liftKind j)

def pair (a b : Ty) : Ty :=
  .abs selectorKind (.app (.app (.var 0) (a.rename Nat.succ)) (b.rename Nat.succ))

def value (p : Ty) : Ty := .app p (.abs .star (.abs .star (.var 1)))
def tag (p : Ty) : Ty := .app p (.abs .star (.abs .star (.var 0)))

def tr (marker : Ty) : Ty → Ty
  | .var i => .var i
  | .app f a => .app (tr marker f) (tr marker a)
  | .abs k b => .abs (liftKind k) (tr (marker.rename Nat.succ) b)
  | .arr a b => pair (.arr (value (tr marker a)) (value (tr marker b))) marker
  | .all k b => pair (.all (liftKind k) (value (tr (marker.rename Nat.succ) b))) marker

private theorem subst_rename_succ (t v : Ty) :
    (t.rename Nat.succ).subst (fun | 0 => v | n+1 => .var n) = t := by
  rw [ConversionCore.tySR]
  have e : (fun i => ((fun | 0 => v | n+1 => .var n) (Nat.succ i))) = Ty.var := by
    funext i
    rfl
  rw [e, ConversionCore.tyIdentity]

/-- The first projection of a pair reduces by constructor conversion. -/
theorem value_pair (a b : Ty) : Conv (value (pair a b)) a := by
  unfold value pair
  apply Conv.trans Conv.beta
  let V : Ty := .abs .star (.abs .star (.var 1))
  have eqA : Ty.subst (fun | 0 => V | n+1 => .var n) (a.rename Nat.succ) = a :=
    subst_rename_succ a V
  have eqB : Ty.subst (fun | 0 => V | n+1 => .var n) (b.rename Nat.succ) = b :=
    subst_rename_succ b V
  change Conv
    (((Ty.abs .star (.abs .star (.var 1))).app
      (Ty.subst (fun | 0 => V | n+1 => .var n) (a.rename Nat.succ))).app
      (Ty.subst (fun | 0 => V | n+1 => .var n) (b.rename Nat.succ))) a
  rw [eqA, eqB]
  apply Conv.trans (Conv.app Conv.beta Conv.refl)
  apply Conv.trans Conv.beta
  change Conv (instantiate (a.rename Nat.succ) b) a
  have hinst : instantiate (a.rename Nat.succ) b = a := by
    unfold instantiate
    rw [ConversionCore.tySR]
    have e : (fun i => ((fun | 0 => b | n+1 => .var n) (Nat.succ i))) = Ty.var := by
      funext i
      rfl
    rw [e, ConversionCore.tyIdentity]
  rw [hinst]
  exact Conv.refl

/-- The second projection of a pair reduces by constructor conversion. -/
theorem tag_pair (a b : Ty) : Conv (tag (pair a b)) b := by
  unfold tag pair
  apply Conv.trans Conv.beta
  let V : Ty := .abs .star (.abs .star (.var 0))
  have eqA : Ty.subst (fun | 0 => V | n+1 => .var n) (a.rename Nat.succ) = a :=
    subst_rename_succ a V
  have eqB : Ty.subst (fun | 0 => V | n+1 => .var n) (b.rename Nat.succ) = b :=
    subst_rename_succ b V
  change Conv
    (((Ty.abs .star (.abs .star (.var 0))).app
      (Ty.subst (fun | 0 => V | n+1 => .var n) (a.rename Nat.succ))).app
      (Ty.subst (fun | 0 => V | n+1 => .var n) (b.rename Nat.succ))) b
  rw [eqA, eqB]
  apply Conv.trans (Conv.app Conv.beta Conv.refl)
  apply Conv.trans Conv.beta
  change Conv (instantiate (.var 0) b) b
  have hinst : instantiate (.var 0) b = b := by
    rfl
  rw [hinst]
  exact Conv.refl

private theorem rename_shift (t : Ty) (r : Nat → Nat) :
    (t.rename Nat.succ).rename (upRen r) = (t.rename r).rename Nat.succ := by
  rw [ConversionCore.tyRR, ConversionCore.tyRR]
  have e : (fun i => upRen r (Nat.succ i)) = (fun i => Nat.succ (r i)) := by
    funext i
    rfl
  rw [e]

private theorem rename_pair (a b : Ty) (r : Nat → Nat) :
    (pair a b).rename r = pair (a.rename r) (b.rename r) := by
  unfold pair
  simp only [Ty.rename]
  rw [rename_shift, rename_shift]
  simp [upRen]

private theorem rename_value (p : Ty) (r : Nat → Nat) :
    (value p).rename r = value (p.rename r) := by
  simp [value, Ty.rename, upRen]

private theorem rename_tag (p : Ty) (r : Nat → Nat) :
    (tag p).rename r = tag (p.rename r) := by
  simp [tag, Ty.rename, upRen]

/-- Translation commutes with type renaming, including the marker under binders. -/
theorem tr_rename (m t : Ty) (r : Nat → Nat) :
    (tr m t).rename r = tr (m.rename r) (t.rename r) := by
  induction t generalizing m r with
  | var => rfl
  | app f a ihf iha => simp [tr, Ty.rename, ihf, iha]
  | abs k b ih =>
      simp only [tr, Ty.rename]
      have h := ih (m.rename Nat.succ) (upRen r)
      rw [h, rename_shift]
  | arr a b iha ihb =>
      simp only [tr]
      change Ty.rename r (pair (.arr (value (tr m a)) (value (tr m b))) m) =
        tr (m.rename r) (.arr (a.rename r) (b.rename r))
      simp only [tr]
      rw [rename_pair]
      simp only [Ty.rename]
      rw [rename_value, iha, rename_value, ihb]
  | all k b ih =>
      simp only [tr]
      change Ty.rename r (pair (.all (liftKind k) (value (tr (m.rename Nat.succ) b))) m) =
        tr (m.rename r) (.all k (b.rename (upRen r)))
      simp only [tr]
      rw [rename_pair]
      simp only [Ty.rename]
      rw [rename_value]
      have h := ih (m.rename Nat.succ) (upRen r)
      rw [h, rename_shift]

private theorem subst_rename_lift (t : Ty) (s : Nat → Ty) :
    (t.rename Nat.succ).subst (liftSub s) = (t.subst s).rename Nat.succ := by
  calc
    (t.rename Nat.succ).subst (liftSub s) =
        t.subst (fun i => liftSub s (Nat.succ i)) :=
      ConversionCore.tySR t Nat.succ (liftSub s)
    _ = t.subst (fun i => (s i).rename Nat.succ) := by
      congr 1
    _ = (t.subst s).rename Nat.succ :=
      (ConversionCore.tyRS t s Nat.succ).symm

private theorem subst_pair (a b : Ty) (s : Nat → Ty) :
    (pair a b).subst s = pair (a.subst s) (b.subst s) := by
  unfold pair
  simp only [Ty.subst, liftSub]
  rw [subst_rename_lift, subst_rename_lift]

private theorem subst_value (p : Ty) (s : Nat → Ty) :
    (value p).subst s = value (p.subst s) := by
  simp [value, Ty.subst, liftSub, Ty.rename, upRen]

private theorem subst_tag (p : Ty) (s : Nat → Ty) :
    (tag p).subst s = tag (p.subst s) := by
  simp [tag, Ty.subst, liftSub, upRen]

private theorem tr_subst (m0 m1 t : Ty) (s s' : Nat → Ty)
    (hs : ∀ i, s' i = tr m0 (s i))
    (hm : m1.subst s' = m0) :
    (tr m1 t).subst s' = tr m0 (t.subst s) := by
  induction t generalizing m0 m1 s s' with
  | var i =>
      simp only [tr, Ty.subst]
      exact hs i
  | app f a ihf iha =>
      simp only [tr, Ty.subst]
      rw [ihf (m0 := m0) (m1 := m1) (s := s) (s' := s') hs hm,
        iha (m0 := m0) (m1 := m1) (s := s) (s' := s') hs hm]
  | abs k b ih =>
      simp only [tr, Ty.subst]
      have hs_lift : ∀ i, (liftSub s') i =
          tr (m0.rename Nat.succ) ((liftSub s) i) := by
        intro i
        cases i with
        | zero => rfl
        | succ i =>
            calc
              (liftSub s') (Nat.succ i) = (s' i).rename Nat.succ := rfl
              _ = (tr m0 (s i)).rename Nat.succ := by rw [hs i]
              _ = tr (m0.rename Nat.succ) ((s i).rename Nat.succ) :=
                tr_rename m0 (s i) Nat.succ
              _ = tr (m0.rename Nat.succ) ((liftSub s) (Nat.succ i)) := by rfl
      have hm_lift : (m1.rename Nat.succ).subst (liftSub s') =
          m0.rename Nat.succ := by
        rw [subst_rename_lift, hm]
      rw [ih (m0 := m0.rename Nat.succ) (m1 := m1.rename Nat.succ)
        (s := liftSub s) (s' := liftSub s') hs_lift hm_lift]
  | arr a b iha ihb =>
      simp only [tr]
      rw [subst_pair]
      simp only [Ty.subst]
      rw [subst_value, iha (m0 := m0) (m1 := m1) (s := s) (s' := s') hs hm,
        subst_value, ihb (m0 := m0) (m1 := m1) (s := s) (s' := s') hs hm, hm]
      simp only [tr]
  | all k b ih =>
      simp only [tr]
      rw [subst_pair]
      simp only [Ty.subst]
      have hs_lift : ∀ i, (liftSub s') i =
          tr (m0.rename Nat.succ) ((liftSub s) i) := by
        intro i
        cases i with
        | zero => rfl
        | succ i =>
            calc
              (liftSub s') (Nat.succ i) = (s' i).rename Nat.succ := rfl
              _ = (tr m0 (s i)).rename Nat.succ := by rw [hs i]
              _ = tr (m0.rename Nat.succ) ((s i).rename Nat.succ) :=
                tr_rename m0 (s i) Nat.succ
              _ = tr (m0.rename Nat.succ) ((liftSub s) (Nat.succ i)) := by rfl
      have hm_lift : (m1.rename Nat.succ).subst (liftSub s') =
          m0.rename Nat.succ := by
        rw [subst_rename_lift, hm]
      rw [subst_value, ih (m0 := m0.rename Nat.succ) (m1 := m1.rename Nat.succ)
        (s := liftSub s) (s' := liftSub s') hs_lift hm_lift, hm]
      simp only [tr]

/-- Translation commutes with the one-step type instantiation used by Fω. -/
theorem tr_instantiate (m body arg : Ty) :
    instantiate (tr (m.rename Nat.succ) body) (tr m arg) =
      tr m (instantiate body arg) := by
  change
    (tr (m.rename Nat.succ) body).subst
        (fun | 0 => tr m arg | n+1 => .var n) =
      tr m (body.subst (fun | 0 => arg | n+1 => .var n))
  have hs : ∀ i, (match i with
      | 0 => tr m arg
      | n+1 => .var n) = tr m (match i with
      | 0 => arg
      | n+1 => .var n) := by
    intro i
    cases i <;> rfl
  exact tr_subst m (m.rename Nat.succ) body
    (fun | 0 => arg | n+1 => .var n)
    (fun | 0 => tr m arg | n+1 => .var n)
    hs (subst_rename_succ m (tr m arg))

private theorem conv_pair {a b c d : Ty} (ha : Conv a c) (hb : Conv b d) :
    Conv (pair a b) (pair c d) := by
  unfold pair
  exact .abs (.app (.app .refl (ConversionNormal.convRename ha Nat.succ))
    (ConversionNormal.convRename hb Nat.succ))

private theorem conv_value {a b : Ty} (h : Conv a b) :
    Conv (value a) (value b) := .app h .refl

private theorem conv_tag {a b : Ty} (h : Conv a b) :
    Conv (tag a) (tag b) := .app h .refl

/-- Translation preserves constructor conversion. -/
theorem tr_conv (m : Ty) (h : Conv a b) : Conv (tr m a) (tr m b) := by
  induction h generalizing m with
  | refl => exact .refl
  | sym h ih => exact .sym (ih m)
  | trans h₁ h₂ ih₁ ih₂ => exact .trans (ih₁ m) (ih₂ m)
  | app h₁ h₂ ih₁ ih₂ => exact .app (ih₁ m) (ih₂ m)
  | abs h ih => exact .abs (ih (m.rename Nat.succ))
  | arr h₁ h₂ ih₁ ih₂ =>
      exact conv_pair (.arr (conv_value (ih₁ m)) (conv_value (ih₂ m))) .refl
  | all h ih =>
      exact conv_pair (.all (conv_value (ih (m.rename Nat.succ)))) .refl
  | @beta k b a =>
      change Conv
        (.app (.abs (liftKind k) (tr (m.rename Nat.succ) b)) (tr m a))
        (tr m (instantiate b a))
      rw [← tr_instantiate m b a]
      exact .beta

end FrontierResearch.Lowering.Decorated
