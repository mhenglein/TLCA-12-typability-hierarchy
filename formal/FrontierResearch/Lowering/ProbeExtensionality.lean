import FrontierResearch.Lowering.UnaryProbe
import FrontierResearch.Lowering.FiniteClients
import FrontierResearch.Lowering.StateTransition
import FrontierResearch.Lowering.LocalSubstitution
import FrontierResearch.Lowering.ObserverPairs

namespace FrontierResearch.Lowering.ProbeExtensionality

open Problem5 Problem5.Omega ConversionNormal ConversionKeys
open FiniteClients

private theorem renameDepth_injective (n : Nat) : Function.Injective (renameDepth n) := by
  induction n with
  | zero => exact Function.injective_id
  | succ n ih =>
    intro a b h
    apply ih
    have h' := congrArg (fun t => t.subst (oneSub Rigid.unitTy)) h
    change ((renameDepth n a).rename Nat.succ).subst (oneSub Rigid.unitTy) =
      ((renameDepth n b).rename Nat.succ).subst (oneSub Rigid.unitTy) at h'
    rw [StateTransition.drop_rename, StateTransition.drop_rename] at h'
    exact h'

private theorem renameDepth_var (n i : Nat) : renameDepth n (.var i) = .var (n + i) := by
  induction n with
  | zero => simp [renameDepth]
  | succ n ih =>
    simp only [renameDepth, Ty.rename, ih]
    congr 1
    omega

private theorem rename_succ_eq_var {t : Ty} {i : Nat}
    (h : t.rename Nat.succ = .var i) : ∃ j, t = .var j ∧ i = j + 1 := by
  cases t with
  | var j =>
    have hi : i = j + 1 := by simpa [Ty.rename] using h.symm
    exact ⟨j, rfl, hi⟩
  | arr a b => cases h
  | all k b => cases h
  | abs k b => cases h
  | app f a => cases h

private theorem renameDepth_not_low_var {n i : Nat} (h : i < n) (t : Ty) :
    renameDepth n t ≠ .var i := by
  induction n generalizing i t with
  | zero => omega
  | succ n ih =>
    intro eq
    obtain ⟨j, inner, index⟩ := rename_succ_eq_var (by simpa [renameDepth] using eq)
    have hj : j < n := by omega
    exact ih hj t inner

private def sampleSub (n : Nat) (a : Ty) : Nat → Ty := liftSubN n (oneSub a)

private theorem sampleSub_low {n i : Nat} (h : i < n) (a : Ty) :
    sampleSub n a i = .var i := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero => rfl
    | succ i =>
      have hi : i < n := by omega
      change (sampleSub n a i).rename Nat.succ = .var (i + 1)
      rw [ih hi]
      rfl

private theorem sampleSub_at (n : Nat) (a : Ty) :
    sampleSub n a n = renameDepth n a := by
  simpa [sampleSub, oneSub] using (liftSubN_at n (oneSub a) 0)

private theorem sampleSub_high (n k : Nat) (a : Ty) :
    sampleSub n a (n + k + 1) = .var (n + k) := by
  have h := liftSubN_at n (oneSub a) (k + 1)
  simpa [sampleSub, oneSub, renameDepth_var, Nat.add_assoc, Nat.add_left_comm,
    Nat.add_comm] using h

private theorem sample_pair_injective {n : Nat} {a b : Ty} (apart : a ≠ b) :
    ∀ i j, sampleSub n a i = sampleSub n a j →
      sampleSub n b i = sampleSub n b j → i = j := by
  intro i j
  by_cases hi : i < n
  · by_cases hj : j < n
    · intro ha hb
      rw [sampleSub_low hi, sampleSub_low hj] at ha
      exact Ty.var.inj ha
    · have hj' : j = n ∨ n < j := Nat.eq_or_lt_of_not_lt hj
      rcases hj' with hjEq | hjGt
      · intro ha _
        rw [sampleSub_low hi, hjEq, sampleSub_at] at ha
        exact (renameDepth_not_low_var hi _ ha.symm).elim
      · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt hjGt
        intro ha _
        rw [sampleSub_low hi, hk, sampleSub_high] at ha
        cases Ty.var.inj ha
        omega
  · have hi' : i = n ∨ n < i := Nat.eq_or_lt_of_not_lt hi
    rcases hi' with hiEq | hiGt
    · by_cases hj : j < n
      · intro ha _
        rw [hiEq, sampleSub_at, sampleSub_low hj] at ha
        exact (renameDepth_not_low_var hj _ ha).elim
      · have hj' : j = n ∨ n < j := Nat.eq_or_lt_of_not_lt hj
        rcases hj' with hjEq | hjGt
        · intro _ _
          omega
        · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt hjGt
          intro ha hb
          rw [hiEq, sampleSub_at, hk, sampleSub_high] at ha
          rw [hiEq, sampleSub_at, hk, sampleSub_high] at hb
          have ea : renameDepth n a = renameDepth n b := ha.trans hb.symm
          exact (apart (renameDepth_injective n ea)).elim
    · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt hiGt
      by_cases hj : j < n
      · intro ha _
        rw [hk, sampleSub_high, sampleSub_low hj] at ha
        cases Ty.var.inj ha
        omega
      · have hj' : j = n ∨ n < j := Nat.eq_or_lt_of_not_lt hj
        rcases hj' with hjEq | hjGt
        · intro ha hb
          rw [hk, sampleSub_high, hjEq, sampleSub_at] at ha
          rw [hk, sampleSub_high, hjEq, sampleSub_at] at hb
          have ea : renameDepth n a = renameDepth n b := ha.symm.trans hb
          exact (apart (renameDepth_injective n ea)).elim
        · obtain ⟨l, hl⟩ := Nat.exists_eq_add_of_lt hjGt
          intro ha _
          rw [hk, sampleSub_high, hl, sampleSub_high] at ha
          have e := Ty.var.inj ha
          omega

private def nodeSize : Ty → Nat
  | .var _ => 1
  | .arr a b => nodeSize a + nodeSize b + 1
  | .all _ b => nodeSize b + 1
  | .abs _ b => nodeSize b + 1
  | .app f a => nodeSize f + nodeSize a + 1

private def occurrences (n : Nat) : Ty → Nat
  | .var i => if i = n then 1 else 0
  | .arr a b => occurrences n a + occurrences n b
  | .all _ b => occurrences (n + 1) b
  | .abs _ b => occurrences (n + 1) b
  | .app f a => occurrences n f + occurrences n a

private theorem nodeSize_pos (t : Ty) : 0 < nodeSize t := by
  induction t <;> simp_all [nodeSize]

private theorem nodeSize_rename (r : Nat → Nat) (t : Ty) :
    nodeSize (t.rename r) = nodeSize t := by
  induction t generalizing r <;> simp_all [Ty.rename, nodeSize]

private theorem nodeSize_renameDepth (n : Nat) (t : Ty) :
    nodeSize (renameDepth n t) = nodeSize t := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [renameDepth]
    rw [nodeSize_rename, ih]

private theorem lift_sampleSub (n : Nat) (a : Ty) :
    liftSub (sampleSub n a) = sampleSub (n + 1) a := by
  rfl

private theorem sampleSub_is_var_of_ne {n i : Nat} (a : Ty) (apart : i ≠ n) :
    ∃ j, sampleSub n a i = .var j := by
  by_cases low : i < n
  · exact ⟨i, sampleSub_low low a⟩
  · have high : n < i := Nat.lt_of_le_of_ne (Nat.le_of_not_gt low) (Ne.symm apart)
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt high
    refine ⟨n + k, ?_⟩
    simpa [hk] using sampleSub_high n k a

private theorem sampleSub_size (n : Nat) (a : Ty) (i : Nat) :
    nodeSize (sampleSub n a i) = if i = n then nodeSize a else 1 := by
  by_cases hit : i = n
  · subst i
    rw [sampleSub_at, nodeSize_renameDepth]
    simp
  · obtain ⟨j, hj⟩ := sampleSub_is_var_of_ne a hit
    rw [hj]
    simp [nodeSize, hit]

private theorem sampleSub_eq_off (n : Nat) (a b : Ty) (i : Nat) (off : i ≠ n) :
    sampleSub n a i = sampleSub n b i := by
  by_cases low : i < n
  · rw [sampleSub_low low a, sampleSub_low low b]
  · have high : n < i := Nat.lt_of_le_of_ne (Nat.le_of_not_gt low) (Ne.symm off)
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt high
    rw [hk, sampleSub_high, sampleSub_high]

private theorem subst_eq_off (n : Nat) (a b : Ty) {t : Ty}
    (off : occurrences n t = 0) :
    t.subst (sampleSub n a) = t.subst (sampleSub n b) := by
  induction t generalizing n with
  | var i =>
    simp only [occurrences] at off
    by_cases h : i = n
    · simp [h] at off
    · change sampleSub n a i = sampleSub n b i
      exact sampleSub_eq_off n a b i h
  | arr l r il ir =>
    simp only [occurrences, Nat.add_eq_zero_iff] at off
    simp only [Ty.subst]
    rw [il (n := n) off.1, ir (n := n) off.2]
  | all k b ih =>
    simp only [occurrences] at off
    simp only [Ty.subst, lift_sampleSub]
    exact congrArg (Ty.all k) (ih (n := n + 1) off)
  | abs k b ih =>
    simp only [occurrences] at off
    simp only [Ty.subst, lift_sampleSub]
    exact congrArg (Ty.abs k) (ih (n := n + 1) off)
  | app f a ihf iha =>
    simp only [occurrences, Nat.add_eq_zero_iff] at off
    simp only [Ty.subst]
    rw [ihf (n := n) off.1, iha (n := n) off.2]

private theorem subst_size_ge (n : Nat) (a : Ty) {t : Ty}
    (hit : 0 < occurrences n t) :
    nodeSize (renameDepth n a) ≤ nodeSize (t.subst (sampleSub n a)) := by
  induction t generalizing n with
  | var i =>
    simp only [occurrences] at hit
    by_cases h : i = n
    · subst i
      simp only [Ty.subst]
      rw [sampleSub_at, nodeSize_renameDepth]
      exact Nat.le_refl _
    · simp [h] at hit
  | arr l r il ir =>
    simp only [occurrences] at hit
    simp only [Ty.subst, nodeSize]
    rcases Nat.lt_or_ge 0 (occurrences n l) with left | left
    · have ge := il (n := n) left
      have positive : 0 < nodeSize (r.subst (sampleSub n a)) := nodeSize_pos _
      omega
    · have right : 0 < occurrences n r := by omega
      have ge := ir (n := n) right
      have positive : 0 < nodeSize (l.subst (sampleSub n a)) := nodeSize_pos _
      omega
  | all k b ih =>
    simp only [occurrences] at hit
    simp only [Ty.subst, nodeSize, lift_sampleSub]
    have gt := ih (n := n + 1) hit
    simp only [nodeSize_renameDepth] at gt ⊢
    omega
  | abs k b ih =>
    simp only [occurrences] at hit
    simp only [Ty.subst, nodeSize, lift_sampleSub]
    have gt := ih (n := n + 1) hit
    simp only [nodeSize_renameDepth] at gt ⊢
    omega
  | app f x ihf ihx =>
    simp only [occurrences] at hit
    simp only [Ty.subst, nodeSize]
    rcases Nat.lt_or_ge 0 (occurrences n f) with left | left
    · have ge := ihf (n := n) left
      have positive : 0 < nodeSize (x.subst (sampleSub n a)) := nodeSize_pos _
      omega
    · have right : 0 < occurrences n x := by omega
      have ge := ihx (n := n) right
      have positive : 0 < nodeSize (f.subst (sampleSub n a)) := nodeSize_pos _
      omega

private def NonVar : Ty → Prop
  | .var _ => False
  | _ => True

private theorem subst_size_gt_nonvar (n : Nat) (a : Ty) {t : Ty}
    (nonvar : NonVar t) (hit : 0 < occurrences n t) :
    nodeSize (renameDepth n a) < nodeSize (t.subst (sampleSub n a)) := by
  cases t with
  | var j => exact nonvar.elim
  | arr l r =>
    simp only [occurrences] at hit
    simp only [Ty.subst, nodeSize]
    rcases Nat.lt_or_ge 0 (occurrences n l) with left | left
    · have ge := subst_size_ge n a left
      have positive : 0 < nodeSize (r.subst (sampleSub n a)) := nodeSize_pos _
      omega
    · have right : 0 < occurrences n r := by omega
      have ge := subst_size_ge n a right
      have positive : 0 < nodeSize (l.subst (sampleSub n a)) := nodeSize_pos _
      omega
  | all k body =>
    simp only [occurrences] at hit
    simp only [Ty.subst, lift_sampleSub, nodeSize]
    have ge := subst_size_ge (n + 1) a hit
    simp only [nodeSize_renameDepth] at ge ⊢
    omega
  | abs k body =>
    simp only [occurrences] at hit
    simp only [Ty.subst, lift_sampleSub, nodeSize]
    have ge := subst_size_ge (n + 1) a hit
    simp only [nodeSize_renameDepth] at ge ⊢
    omega
  | app f x =>
    simp only [occurrences] at hit
    simp only [Ty.subst, nodeSize]
    rcases Nat.lt_or_ge 0 (occurrences n f) with left | left
    · have ge := subst_size_ge n a left
      have positive : 0 < nodeSize (x.subst (sampleSub n a)) := nodeSize_pos _
      omega
    · have right : 0 < occurrences n x := by omega
      have ge := subst_size_ge n a right
      have positive : 0 < nodeSize (f.subst (sampleSub n a)) := nodeSize_pos _
      omega

private theorem var_nonvar_contra {n i : Nat} {a b t : Ty} (apart : a ≠ b)
    (nonvar : NonVar t)
    (left : sampleSub n a i = t.subst (sampleSub n a))
    (right : sampleSub n b i = t.subst (sampleSub n b)) : False := by
  cases t with
  | var j => exact nonvar.elim
  | arr l r =>
    by_cases hitIndex : i = n
    · subst i
      by_cases off : occurrences n (.arr l r) = 0
      · have same := subst_eq_off n a b off
        have eq : sampleSub n a n = sampleSub n b n := left.trans (same.trans right.symm)
        rw [sampleSub_at, sampleSub_at] at eq
        exact apart (renameDepth_injective n eq)
      · have hit : 0 < occurrences n (.arr l r) := Nat.pos_of_ne_zero off
        have gt := subst_size_gt_nonvar n a (by simp [NonVar]) hit
        have sizes := congrArg nodeSize left
        rw [sampleSub_at] at sizes
        simp only [Ty.subst, nodeSize] at sizes gt
        omega
    · obtain ⟨j, hj⟩ := sampleSub_is_var_of_ne a hitIndex
      rw [hj] at left
      cases left
  | all k body =>
    by_cases hitIndex : i = n
    · subst i
      by_cases off : occurrences n (.all k body) = 0
      · have same := subst_eq_off n a b off
        have eq : sampleSub n a n = sampleSub n b n := left.trans (same.trans right.symm)
        rw [sampleSub_at, sampleSub_at] at eq
        exact apart (renameDepth_injective n eq)
      · have hit : 0 < occurrences n (.all k body) := Nat.pos_of_ne_zero off
        have gt := subst_size_gt_nonvar n a (by simp [NonVar]) hit
        have sizes := congrArg nodeSize left
        rw [sampleSub_at] at sizes
        simp only [Ty.subst, nodeSize] at sizes gt
        omega
    · obtain ⟨j, hj⟩ := sampleSub_is_var_of_ne a hitIndex
      rw [hj] at left
      cases left
  | abs k body =>
    by_cases hitIndex : i = n
    · subst i
      by_cases off : occurrences n (.abs k body) = 0
      · have same := subst_eq_off n a b off
        have eq : sampleSub n a n = sampleSub n b n := left.trans (same.trans right.symm)
        rw [sampleSub_at, sampleSub_at] at eq
        exact apart (renameDepth_injective n eq)
      · have hit : 0 < occurrences n (.abs k body) := Nat.pos_of_ne_zero off
        have gt := subst_size_gt_nonvar n a (by simp [NonVar]) hit
        have sizes := congrArg nodeSize left
        rw [sampleSub_at] at sizes
        simp only [Ty.subst, nodeSize] at sizes gt
        omega
    · obtain ⟨j, hj⟩ := sampleSub_is_var_of_ne a hitIndex
      rw [hj] at left
      cases left
  | app f x =>
    by_cases hitIndex : i = n
    · subst i
      by_cases off : occurrences n (.app f x) = 0
      · have same := subst_eq_off n a b off
        have eq : sampleSub n a n = sampleSub n b n := left.trans (same.trans right.symm)
        rw [sampleSub_at, sampleSub_at] at eq
        exact apart (renameDepth_injective n eq)
      · have hit : 0 < occurrences n (.app f x) := Nat.pos_of_ne_zero off
        have gt := subst_size_gt_nonvar n a (by simp [NonVar]) hit
        have sizes := congrArg nodeSize left
        rw [sampleSub_at] at sizes
        simp only [Ty.subst, nodeSize] at sizes gt
        omega
    · obtain ⟨j, hj⟩ := sampleSub_is_var_of_ne a hitIndex
      rw [hj] at left
      cases left

private theorem subst_pair_injective_at {n : Nat} {a b p q : Ty} (apart : a ≠ b)
    (left : p.subst (sampleSub n a) = q.subst (sampleSub n a))
    (right : p.subst (sampleSub n b) = q.subst (sampleSub n b)) : p = q := by
  induction p generalizing q n with
  | var i =>
    simp only [Ty.subst] at left right
    cases q with
    | var j =>
      exact congrArg (fun j => Ty.var j) (sample_pair_injective apart i j left right)
    | arr l r =>
      exact (var_nonvar_contra (t := .arr l r) apart (by simp [NonVar]) left right).elim
    | all k body =>
      exact (var_nonvar_contra (t := .all k body) apart (by simp [NonVar]) left right).elim
    | abs k body =>
      exact (var_nonvar_contra (t := .abs k body) apart (by simp [NonVar]) left right).elim
    | app f x =>
      exact (var_nonvar_contra (t := .app f x) apart (by simp [NonVar]) left right).elim
  | arr l r il ir =>
    simp only [Ty.subst] at left right
    cases q with
    | var j =>
      exact (var_nonvar_contra (t := .arr l r) apart (by simp [NonVar]) left.symm right.symm).elim
    | arr l' r' =>
      simp only [Ty.subst] at left right
      obtain ⟨leftL, leftR⟩ := Ty.arr.inj left
      obtain ⟨rightL, rightR⟩ := Ty.arr.inj right
      rw [il leftL rightL, ir leftR rightR]
    | all k body | abs k body | app f body =>
      cases left
  | all k body ih =>
    simp only [Ty.subst] at left right
    cases q with
    | var j =>
      exact (var_nonvar_contra (t := .all k body) apart (by simp [NonVar]) left.symm right.symm).elim
    | arr l r | abs k r | app l r =>
      cases left
    | all k' body' =>
      simp only [Ty.subst, lift_sampleSub] at left right
      have sameKind : k = k' := (Ty.all.inj left).1
      cases sameKind
      have leftBody := (Ty.all.inj left).2
      have rightBody := (Ty.all.inj right).2
      exact congrArg (Ty.all k) (ih (q := body') (n := n + 1) leftBody rightBody)
  | abs k body ih =>
    simp only [Ty.subst] at left right
    cases q with
    | var j =>
      exact (var_nonvar_contra (t := .abs k body) apart (by simp [NonVar]) left.symm right.symm).elim
    | arr l r | all k r | app l r =>
      cases left
    | abs k' body' =>
      simp only [Ty.subst, lift_sampleSub] at left right
      have sameKind : k = k' := (Ty.abs.inj left).1
      cases sameKind
      have leftBody := (Ty.abs.inj left).2
      have rightBody := (Ty.abs.inj right).2
      exact congrArg (Ty.abs k) (ih (q := body') (n := n + 1) leftBody rightBody)
  | app f x ihf ihx =>
    simp only [Ty.subst] at left right
    cases q with
    | var j =>
      exact (var_nonvar_contra (t := .app f x) apart (by simp [NonVar]) left.symm right.symm).elim
    | arr l r | all k r | abs k r =>
      cases left
    | app f' x' =>
      simp only [Ty.subst] at left right
      obtain ⟨leftF, leftX⟩ := Ty.app.inj left
      obtain ⟨rightF, rightX⟩ := Ty.app.inj right
      rw [ihf leftF rightF, ihx leftX rightX]

private theorem probe_at (g x : Ty) : instantiate (UnaryProbe.probe g) x = .app g x := by
  change Ty.app ((g.rename Nat.succ).subst (oneSub x)) x = .app g x
  rw [StateTransition.drop_rename]

/-- Two distinct proper probes determine every unary constructor body.

The body is normalized at the fresh probe variable.  Equality at the two
proper inputs becomes equality after substitutions that differ only at the
hole.  `subst_pair_injective_at` then recovers literal equality of the two
normal bodies, so the equality transfers to every proper input. -/
theorem two_samples
    (kg : HasKind d g Rigid.unary) (ky : HasKind d y Rigid.unary)
    (ka : HasKind d a .star) (kb : HasKind d b .star)
    (kt : HasKind d t .star) (apart : ¬ Conv a b)
    (left : Conv (.app g a) (.app y a))
    (right : Conv (.app g b) (.app y b)) :
    Conv (.app g t) (.app y t) := by
  let pg := UnaryProbe.probe_kind kg
  let py := UnaryProbe.probe_kind ky
  let bg := (ConversionKeys.key pg).val
  let bodyY := (ConversionKeys.key py).val
  let na := (ConversionKeys.key ka).val
  let nb := (ConversionKeys.key kb).val
  have apart' : na ≠ nb := by
    intro same
    apply apart
    exact (ConversionKeys.key_eq_iff ka kb).mp same
  have evalG {z w : Ty} (eq : Conv z w) :
      Conv (.app g z) (instantiate bg w) := by
    rw [← probe_at g z]
    exact LocalKinding.inst_congr (ConversionKeys.key pg).property.2 eq
  have evalY {z w : Ty} (eq : Conv z w) :
      Conv (.app y z) (instantiate bodyY w) := by
    rw [← probe_at y z]
    exact LocalKinding.inst_congr (ConversionKeys.key py).property.2 eq
  have atA : Conv (instantiate bg na) (instantiate bodyY na) := by
    exact (evalG (ConversionKeys.key ka).property.2).sym.trans
      (left.trans (evalY (ConversionKeys.key ka).property.2))
  have atB : Conv (instantiate bg nb) (instantiate bodyY nb) := by
    exact (evalG (ConversionKeys.key kb).property.2).sym.trans
      (right.trans (evalY (ConversionKeys.key kb).property.2))
  have normalG (u : Ty) (hu : HasKind d u .star) :
      BetaNormal (instantiate bg (ConversionKeys.key hu).val) := by
    exact LocalSubstitution.proper_inst_normal
      (LocalKinding.key_kind pg) (ConversionKeys.key pg).property.1
      (ConversionKeys.key hu).property.1
  have normalY (u : Ty) (hu : HasKind d u .star) :
      BetaNormal (instantiate bodyY (ConversionKeys.key hu).val) := by
    exact LocalSubstitution.proper_inst_normal
      (LocalKinding.key_kind py) (ConversionKeys.key py).property.1
      (ConversionKeys.key hu).property.1
  have rawA : instantiate bg na = instantiate bodyY na :=
    ObserverPairs.same_normal (normalG a ka) (normalY a ka) atA
  have rawB : instantiate bg nb = instantiate bodyY nb :=
    ObserverPairs.same_normal (normalG b kb) (normalY b kb) atB
  have bodyEq : bg = bodyY := by
    apply subst_pair_injective_at (n := 0) (a := na) (b := nb) apart'
    · change instantiate bg na = instantiate bodyY na
      exact rawA
    · change instantiate bg nb = instantiate bodyY nb
      exact rawB
  have targetEq : instantiate bg (ConversionKeys.key kt).val =
      instantiate bodyY (ConversionKeys.key kt).val := by
    exact congrArg (fun z => instantiate z (ConversionKeys.key kt).val) bodyEq
  have targetConv : Conv (instantiate bg (ConversionKeys.key kt).val)
      (instantiate bodyY (ConversionKeys.key kt).val) := targetEq ▸ .refl
  exact (evalG (ConversionKeys.key kt).property.2).trans
    (targetConv.trans (evalY (ConversionKeys.key kt).property.2).sym)

end FrontierResearch.Lowering.ProbeExtensionality
