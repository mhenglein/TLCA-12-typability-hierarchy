import FrontierResearch.Lowering.MonomorphicObservation

/-! A closed monomorphic constructor can be observed at any fixed proper
type. The special marker used by MonomorphicObservation is convenient for
reading the tree, but it is not needed for injectivity. -/
namespace FrontierResearch.Lowering.MonomorphicPoint

open Problem5 Problem5.Omega
open ConversionCore ConversionNormal MonomorphicObservation

/- A simple positive measure on constructor syntax. The unit cost for a
variable is two so that an arrow with two positive subtrees cannot have the
same mass as one substituted variable. -/
def mass : Ty → Nat
  | .var _ => 2
  | .arr a b => mass a + mass b
  | .all _ b => mass b + 1
  | .abs _ b => mass b + 1
  | .app f a => mass f + mass a

theorem mass_pos (t : Ty) : 0 < mass t := by
  induction t with
  | var => simp [mass]
  | arr a b ia ib => simp only [mass]; omega
  | all k b ih => simp only [mass]; omega
  | abs k b ih => simp only [mass]; omega
  | app f a ihf iha => simp only [mass]; omega

def leaves : Ty → Nat
  | .var _ => 1
  | .arr a b => leaves a + leaves b
  | .all _ b => 0
  | .abs _ b => 0
  | .app f a => 0

theorem leaves_pos {t : Ty} (h : ArrowTree t) : 0 < leaves t := by
  induction h with
  | var => simp [leaves]
  | arr l r il ir => simp only [leaves]; omega

def fillAt (t x : Ty) : Ty := instantiate t x

theorem mass_fillAt {t x : Ty} (h : ArrowTree t) :
    mass (fillAt t x) = leaves t * mass x := by
  induction h with
  | var => simp [fillAt, instantiate, Ty.subst, leaves]
  | arr l r il ir =>
      change mass (.arr (fillAt _ x) (fillAt _ x)) =
        (leaves _ + leaves _) * mass x
      simp only [mass]
      rw [il, ir, Nat.add_mul]

theorem fillAt_normal {t x : Ty} (ht : ArrowTree t)
    (hx : BetaNormal x) : BetaNormal (fillAt t x) := by
  induction ht with
  | var => simpa [fillAt, instantiate, Ty.subst] using hx
  | arr l r il ir =>
      simpa [fillAt, instantiate, Ty.subst] using BetaNormal.arr il ir

theorem fillAt_conv_reflect {t s x : Ty} (ht : ArrowTree t) (hs : ArrowTree s)
    (hx : BetaNormal x) (h : Conv (fillAt t x) (fillAt s x)) :
    fillAt t x = fillAt s x := by
  obtain ⟨z, l, r⟩ := convJoin h
  exact (normalStarEq (fillAt_normal ht hx) l).symm.trans
    (normalStarEq (fillAt_normal hs hx) r)

theorem fillAt_injective {t s x : Ty} (ht : ArrowTree t) (hs : ArrowTree s)
    (hx : BetaNormal x) (h : fillAt t x = fillAt s x) : t = s := by
  induction ht generalizing s with
  | var =>
      cases hs with
      | var => rfl
      | @arr a b l r =>
          have hm := congrArg mass h
          have positive := mass_pos x
          rw [mass_fillAt (x := x) (ArrowTree.var),
            mass_fillAt (x := x) (ArrowTree.arr l r)] at hm
          have lp := leaves_pos l
          have rp := leaves_pos r
          have hmul (n : Nat) (hn : 0 < n) : mass x ≤ n * mass x := by
            obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
            simp only [Nat.succ_mul]
            omega
          have hsum : mass x + mass x ≤ (leaves a + leaves b) * mass x := by
            rw [Nat.add_mul]
            exact Nat.add_le_add (hmul _ lp) (hmul _ rp)
          simp only [leaves, Nat.one_mul] at hm
          omega
  | @arr a b l r il ir =>
      cases hs with
      | var =>
          have hm := congrArg mass h
          have positive := mass_pos x
          rw [mass_fillAt (x := x) (ArrowTree.arr l r),
            mass_fillAt (x := x) (ArrowTree.var)] at hm
          have lp := leaves_pos l
          have rp := leaves_pos r
          have hmul (n : Nat) (hn : 0 < n) : mass x ≤ n * mass x := by
            obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
            simp only [Nat.succ_mul]
            omega
          have hsum : mass x + mass x ≤ (leaves a + leaves b) * mass x := by
            rw [Nat.add_mul]
            exact Nat.add_le_add (hmul _ lp) (hmul _ rp)
          simp only [leaves, Nat.one_mul] at hm
          omega
      | arr l' r' =>
          simp only [fillAt, instantiate, Ty.subst] at h
          obtain ⟨hl, hr⟩ := Ty.arr.inj h
          have tl := il l' hl
          have tr := ir r' hr
          cases tl
          cases tr
          rfl

/- The same mass argument also handles two different markers when their
normal forms have equal mass. -/
theorem fillAt_equal_mass {t s x y : Ty} (ht : ArrowTree t) (hs : ArrowTree s)
    (hx : BetaNormal x) (hy : BetaNormal y) (argMass : mass x = mass y)
    (same : fillAt t x = fillAt s y) : t = s := by
  induction ht generalizing s x y with
  | var =>
      cases hs with
      | var => rfl
      | @arr a b l r =>
          have hm := congrArg mass same
          rw [mass_fillAt (x := x) (ArrowTree.var),
            mass_fillAt (x := y) (ArrowTree.arr l r)] at hm
          simp only [leaves, Nat.one_mul] at hm
          have lp := leaves_pos l
          have rp := leaves_pos r
          have positive := mass_pos y
          have hmul (n : Nat) (hn : 0 < n) : mass y ≤ n * mass y := by
            obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
            simp only [Nat.succ_mul]
            omega
          have hsum : mass y + mass y ≤ (leaves a + leaves b) * mass y := by
            rw [Nat.add_mul]
            exact Nat.add_le_add (hmul _ lp) (hmul _ rp)
          have hm' : mass y = (leaves a + leaves b) * mass y :=
            argMass.symm.trans hm
          omega
  | @arr a b l r il ir =>
      cases hs with
      | var =>
          have hm := congrArg mass same
          rw [mass_fillAt (x := x) (ArrowTree.arr l r),
            mass_fillAt (x := y) (ArrowTree.var)] at hm
          simp only [leaves, Nat.one_mul] at hm
          have lp := leaves_pos l
          have rp := leaves_pos r
          have positive := mass_pos y
          have hmul (n : Nat) (hn : 0 < n) : mass y ≤ n * mass y := by
            obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
            simp only [Nat.succ_mul]
            omega
          have hsum : mass y + mass y ≤ (leaves a + leaves b) * mass y := by
            rw [Nat.add_mul]
            exact Nat.add_le_add (hmul _ lp) (hmul _ rp)
          have hm' : (leaves a + leaves b) * mass y = mass y :=
            (congrArg (fun n => (leaves a + leaves b) * n) argMass).symm.trans hm
          omega
      | @arr a' b' l' r' =>
          simp only [fillAt, instantiate, Ty.subst] at same
          obtain ⟨hl, hr⟩ := Ty.arr.inj same
          have tl := il l' hx hy argMass hl
          have tr := ir r' hx hy argMass hr
          cases tl
          cases tr
          rfl

theorem closed_arrow_observation_iff_normal {g j : Ty}
    (hg : ClosedArrowConstructor g) (hj : ClosedArrowConstructor j)
    (hs : BetaNormal s) :
    Conv (.app g s) (.app j s) ↔ Conv g j := by
  rcases hg with ⟨t, ht, _, hgt⟩
  rcases hj with ⟨u, hu, _, hju⟩
  constructor
  · intro h
    have middle : Conv (.app (.abs .star t) s) (.app (.abs .star u) s) :=
      (Conv.app hgt .refl).sym.trans (h.trans (Conv.app hju .refl))
    have observed : Conv (fillAt t s) (fillAt u s) :=
      Conv.beta.sym.trans (middle.trans Conv.beta)
    have equal := fillAt_conv_reflect ht hu hs observed
    have tree := fillAt_injective ht hu hs equal
    cases tree
    exact hgt.trans hju.sym
  · intro h
    exact Conv.app h .refl

/- The normal-form hypothesis can be discharged for any well-kinded proper
marker by normalizing that marker once. -/
theorem closed_arrow_observation_iff_kind {d : List Kind} {g j s : Ty}
    (hg : ClosedArrowConstructor g) (hj : ClosedArrowConstructor j)
    (hs : HasKind d s .star) :
    Conv (.app g s) (.app j s) ↔ Conv g j := by
  let n := (ConversionKeys.key hs).val
  have hn : BetaNormal n := (ConversionKeys.key hs).property.1
  have sn : Conv s n := (ConversionKeys.key hs).property.2
  constructor
  · intro h
    have atN : Conv (.app g n) (.app j n) :=
      (Conv.app .refl sn).sym.trans (h.trans (Conv.app .refl sn))
    exact (closed_arrow_observation_iff_normal hg hj hn).mp atN
  · intro h
    exact Conv.app h .refl

end FrontierResearch.Lowering.MonomorphicPoint
