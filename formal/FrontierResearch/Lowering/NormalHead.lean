import FrontierResearch.Lowering.CriticalDemands
import FrontierResearch.Lowering.OneUnusedSplice

/-! When the entire head contractum is beta normal, copies of a lambda only
need one type. A neutral copy can take the bottom type and then any result. -/
namespace FrontierResearch.Lowering.NormalHead

open Problem5 Problem5.Omega Subject SingleRedex FixedOperator
open CriticalDemands SubjectPreservation

private abbrev bot := FreeHeadLowering.bottom
private theorem kb : F1.HasKind [] bot .star := .all (.var rfl)

/-- Give each leading lambda a bottom domain and the final neutral term
the bottom type. This type is closed and independent of variable names. -/
def normalType : Term → Ty
  | .lam b => .arr bot (normalType b)
  | .var _ | .app _ _ => bot

private theorem proper (m : Term) : F1.HasKind [] (normalType m) .star := by
  induction m with
  | var | app => exact kb
  | lam b ih => exact .arr kb ih

private theorem type_rename (m : Term) (r : Nat → Nat) : normalType (rename r m) = normalType m := by
  induction m generalizing r with
  | var | app => rfl
  | lam b ih => simp [normalType,rename,ih]

private def Fits (r : Term) (a : Ty) : Prop := ∀ b, r = .lam b → a = normalType r
private abbrev Can (g : List Ty) (m r : Term) : Prop :=
  ∀ t, F1.HasKind [] t .star → Fits r t → F1.HasType [] g m t

private theorem own_type (r : Term) : Fits r (normalType r) := fun _ _ => rfl

private theorem fits_rename (r : Nat → Nat) (m : Term) (t : Ty) : Fits (rename r m) t ↔ Fits m t := by
  cases m <;> simp [Fits,rename,normalType,type_rename]

private theorem app_normal (h : redexes (.app f v) = 0) :
    redexes f = 0 ∧ redexes v = 0 ∧ ∀ b, f ≠ .lam b := by
  change _ + redexes f + redexes v = 0 at h
  refine ⟨by omega,by omega,?_⟩
  rintro b rfl
  change 1 + redexes (.lam b) + redexes v = 0 at h
  omega

private theorem combine (fn : Can g f fr) (arg : F1.HasType [] g v a) (ne : ∀ b, fr ≠ .lam b) :
    Can g (.app f v) (.app fr vr) := by
  intro t kt _
  exact .app (fn (.arr a t) (.arr (F1.Boundary.typing_is_proper arg) kt) (fun b eq => (ne b eq).elim)) arg

private theorem from_vars (b : Term) (s : Nat → Term) (normal : redexes (subst s b) = 0)
    (lookup : ∀ i, 0 < occurrences i b → Can g (.var i) (s i)) : Can g b (subst s b) := by
  induction b generalizing s g with
  | var i => exact lookup i (by simp [occurrences])
  | lam b ih =>
    intro t _ fit
    have eq := fit (subst (lift s) b) rfl
    rw [eq]
    apply F1.HasType.lam kb
    apply ih (lift s) normal _ _ (proper _) (own_type _)
    intro i use
    cases i with
    | zero => exact fun t kt _ => .inst (.var (a := bot) rfl kb) kt
    | succ i =>
      intro t kt ft
      exact typing_weaken_head (lookup i use t kt ((fits_rename Nat.succ (s i) t).mp ft)) bot
  | app f v ihf ihv =>
    obtain ⟨nf,nv,ne⟩ := app_normal normal
    have hf := ihf s nf (g := g) (fun i use => lookup i (by simp only [occurrences]; omega))
    have hv := ihv s nv (g := g) (fun i use => lookup i (by simp only [occurrences]; omega))
    exact combine hf (hv _ (proper _) (own_type _)) ne

private theorem used_index (m : Term) (use : 0 < occurrences i m) : i < freeWidth m := by
  by_cases far : freeWidth m ≤ i
  · exact ((Nat.ne_of_gt use) (OneUnusedSplice.no_far_use m i far)).elim
  · omega

private theorem normal_in_context (m : Term) (normal : redexes m = 0) (fit : freeWidth m ≤ n) :
    Can (context n) m m := by
  have eq : subst Term.var m = m := (VariableSpine.subst_vars m id).trans (rename_id m)
  have h := from_vars m Term.var (by rwa [eq]) (g := context n) (by
    intro i use t kt _
    have hi := Nat.lt_of_lt_of_le (used_index m use) fit
    exact .inst (.var (a := bot) (by simp [context,hi]) kb) kt)
  rwa [eq] at h

private theorem used_normal (b : Term) (s : Nat → Term) (norm : redexes (subst s b) = 0)
    (positive : 0 < occurrences i b) : redexes (s i) = 0 := by
  induction b generalizing s i with
  | var j =>
    by_cases e : i = j
    · subst j; exact norm
    · simp [occurrences,e] at positive
  | lam b ih =>
    have low := ih (lift s) norm (i := i+1) positive
    simpa [lift,VariableSpine.redexes_rename] using low
  | app f v ihf ihv =>
    obtain ⟨nf,nv,_⟩ := app_normal norm
    change 0 < occurrences i f + occurrences i v at positive
    by_cases used : 0 < occurrences i f
    · exact ihf s nf used
    · exact ihv s nv (by omega)

private theorem declared (u : Term) : Can (normalType u :: g) (.var 0) u := by
  intro t kt fits
  cases u with
  | var | app => exact .inst (.var (a := bot) rfl kb) kt
  | lam b =>
    rw [fits b rfl]
    exact .var rfl (proper _)

private theorem through_spine (vs : List Term)
    (root : redexes raw = 0 → freeWidth raw ≤ n → Can (context n) f raw)
    (norm : redexes (Splice.apps raw vs) = 0) (fit : freeWidth (Splice.apps raw vs) ≤ n) :
    Can (context n) (Splice.apps f vs) (Splice.apps raw vs) := by
  induction vs generalizing f raw with
  | nil => exact root norm fit
  | cons v vs ih =>
    apply ih (f := .app f v) (raw := .app raw v) _ norm fit
    intro h width
    have parts := Nat.max_le.mp width
    obtain ⟨nf,nv,ne⟩ := app_normal h
    exact combine (root nf parts.1) (normal_in_context v nv parts.2 _ (proper _) (own_type _)) ne

/-- At any positive use count, full normality of the head contractum types
the unreduced program. The type is computed from the leading lambdas of that
contractum. No typing of the source or operand is assumed. -/
theorem positive (use : 0 < occurrences 0 b) (norm : redexes (Splice.apps (inst b u) vs) = 0)
    (bodyFit : freeWidth b ≤ n+1) (argFit : freeWidth u ≤ n) (fit : freeWidth (Splice.apps (inst b u) vs) ≤ n) :
    F1.HasType [] (context n) (Splice.apps (.app (.lam b) u) vs) (normalType (Splice.apps (inst b u) vs)) := by
  apply through_spine vs (raw := inst b u) _ norm fit _ (proper _) (own_type _)
  intro normal _
  have nu : redexes u = 0 := used_normal b (one u) normal use
  have arg := normal_in_context u nu argFit _ (proper _) (own_type _)
  have body := from_vars b (one u) normal (g := normalType u :: context n) (by
    intro i used
    cases i with
    | zero => exact declared u
    | succ i =>
      have bound := used_index b used
      have hi : i < n := by omega
      exact fun t kt _ => .inst (.var (a := bot) (by simp [context,hi]) kb) kt)
  exact fun t kt okay => .app (.lam (proper _) (body t kt okay)) arg

private theorem operand_typable (good : F1.Typable (Splice.apps (.app (.lam b) u) vs)) : F1.Typable u := by
  have head {f : Term} (vs : List Term) (ht : F1.Typable (Splice.apps f vs)) : F1.Typable f := by
    induction vs generalizing f with
    | nil => exact ht
    | cons v vs ih => exact FixedResultReduction.function_typable (ih ht)
  exact FixedResultReduction.argument_typable (head vs good)

/-- With a normal head contractum the only remaining obligation is the
operand itself. This includes an erased, open or nonnormal operand. -/
theorem typable_iff (norm : redexes (Splice.apps (inst b u) vs) = 0) :
    F1.Typable (Splice.apps (.app (.lam b) u) vs) ↔ F1.Typable u := by
  refine ⟨operand_typable,?_⟩
  intro arg
  by_cases erased : occurrences 0 b = 0
  · exact CriticalHead.head_erasure erased arg (normal_typable norm)
  · let n := freeWidth b + freeWidth u + freeWidth (Splice.apps (inst b u) vs)
    have ht := positive (n := n) (by omega) norm (by dsimp [n]; omega)
      (by dsimp [n]; omega) (by dsimp [n]; omega)
    refine ⟨[],context n,_,trivial,?_,ht⟩
    intro z hz
    exact (List.mem_replicate.mp hz).2 ▸ kb

/-- Contracting a critical head always leaves another beta redex. -/
theorem critical_contractum (h : CriticalHead.Critical (Splice.apps (.app (.lam b) u) vs)) :
    0 < redexes (Splice.apps (inst b u) vs) := by
  by_cases normal : redexes (Splice.apps (inst b u) vs) = 0
  · exact (h.fails ((typable_iff normal).mpr h.operand)).elim
  · omega

end FrontierResearch.Lowering.NormalHead
