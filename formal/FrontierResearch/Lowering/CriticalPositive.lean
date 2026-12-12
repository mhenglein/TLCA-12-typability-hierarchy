import FrontierResearch.Lowering.CriticalPositiveBody
import FrontierResearch.Lowering.CriticalPositiveHead
import FrontierResearch.Lowering.CriticalPositiveCall

/-! Two selected non-erasing contractions. Only the two selected binders
must be used. No assumption is made on the remaining abstractions. -/
namespace FrontierResearch.Lowering.CriticalPositive

open Problem5 Problem5.Omega Subject SubjectPreservation CriticalDemands
open FreeHeadLowering (bottom freeHead)
open ProbeSingleStep SingleRedex FixedOperator PolymorphicExpansion

private def Goal (m : Term) : Prop :=
  ∀ {f v n c a w}, Hit f v m n → 0 < occurrences 0 f →
    Hit c a n w → 0 < occurrences 0 c → redexes w = 0 → F1.Typable m

private theorem single (s : Hit f v m n) (pos : 0 < occurrences 0 f)
    (nf : redexes n = 0) : F1.Typable m := by
  apply NormalHead.develop_to_normal_typable _ nf
  induction s with
  | beta => exact .beta (.refl _) (.refl _) pos
  | lam _ ih => exact .lam (ih nf)
  | left _ ih =>
    unfold redexes at nf
    exact .app (ih (by omega)) (.refl _)
  | right _ ih =>
    unfold redexes at nf
    exact .app (.refl _) (ih (by omega))

private theorem used_inside (b : Term) (vs : List Term) :
    occurrences 0 b ≤ occurrences 0 (CriticalSpine.inside b vs) := by
  induction vs generalizing b with
  | nil => exact Nat.le_refl _
  | cons v vs ih =>
    exact Nat.le_trans (Nat.le_add_right _ _) (ih (.app b (rename Nat.succ v)))

private theorem free_spine (i : Nat) (vs : List Term) :
    freeHead 0 (Splice.apps (.var i) vs) = true := by
  suffices ∀ f, freeHead 0 f = true → freeHead 0 (Splice.apps f vs) = true from this _ rfl
  induction vs with
  | nil => exact fun _ h => h
  | cons a _ ih => exact fun f h => ih (.app f a) h

private theorem stays_free (s : Hit f v m n) (h : freeHead 0 m = true) :
    freeHead 0 n = true := by
  induction s with
  | beta | lam => contradiction
  | left _ ih => exact ih h
  | right => exact h

private theorem combine (op : F1.Typable (Splice.apps (.var i) vs))
    (arg : F1.Typable v) : F1.Typable (.app (Splice.apps (.var i) vs) v) := by
  let n := max (freeWidth (Splice.apps (.var i) vs)) (freeWidth v)
  have fn := CriticalHead.free_spine_at_bottom (n := n) op (Nat.le_max_left ..)
  obtain ⟨q,h⟩ := CriticalHead.common_context (n := n) arg (Nat.le_max_right ..)
  have kb : F1.HasKind [] bottom .star := .all (.var rfl)
  have wf : WellFormed [] (context n) := fun _ h => (List.mem_replicate.mp h).2 ▸ kb
  exact ⟨[],context n,bottom,trivial,wf,
    .app (.inst fn (.arr (F1.Boundary.typing_is_proper h) kb)) h⟩

private theorem splitFree (i : Nat) (vs : List Term)
    (l : Goal (Splice.apps (.var i) vs)) (r : Goal v) :
    Goal (.app (Splice.apps (.var i) vs) v) := by
  intro f a n c u w s pos t use nf
  have free := free_spine i vs
  generalize eq : Splice.apps (.var i) vs = z at s free
  cases s with
  | beta => contradiction
  | left step =>
    have still := stays_free step free
    cases t with
    | beta => contradiction
    | left next =>
      subst z
      unfold redexes at nf
      exact combine (l step pos next use (by omega)) (normal_typable (by omega))
    | right next =>
      subst z
      unfold redexes at nf
      exact combine (single step pos (by omega)) (single next use (by omega))
  | right step =>
    cases t with
    | beta => contradiction
    | left next =>
      subst z
      unfold redexes at nf
      exact combine (single next use (by omega)) (single step pos (by omega))
    | right next =>
      subst z
      unfold redexes at nf
      exact combine (normal_typable (by omega)) (r step pos next use (by omega))

private theorem reduce_to_head (head : ∀ b u vs, Goal (Splice.apps (.app (.lam b) u) vs))
    (m : Term) : Goal m := by
  induction m with
  | var => intro _ _ _ _ _ _ hit; cases hit
  | lam b ih =>
    intro _ _ _ _ _ _ s pos t use nf
    cases s with
    | lam sub =>
      cases t with
      | lam next => exact CriticalHead.lambda_of_body (ih sub pos next use nf)
  | app f v l r =>
    rcases CriticalHead.head_cases f with ⟨b,rfl⟩ | ⟨i,vs,rfl⟩ | ⟨b,u,vs,rfl⟩
    · exact head b v []
    · exact splitFree i vs l r
    · have eq : (Splice.apps (.app (.lam b) u) vs).app v =
          Splice.apps (.app (.lam b) u) (vs ++ [v]) := by simp [Splice.apps,List.foldl_append]
      rw [eq]
      exact @head b u (vs ++ [v])

private theorem copies (b : Term) (s : Nat → Term) (i : Nat) :
    occurrences i b * redexes (s i) ≤ redexes (subst s b) := by
  induction b generalizing s i with
  | var j =>
    by_cases eq : i = j
    · subst j; simp [occurrences,subst]
    simp [occurrences,eq]
  | lam b ih =>
    have below := ih (lift s) (i+1)
    simpa [lift,VariableSpine.redexes_rename,occurrences,subst,redexes] using below
  | app f v l r =>
    have left := l s i
    have right := r s i
    simp only [occurrences,Nat.add_mul,subst,redexes]
    omega

/-- A duplicated operand containing a redex leaves at least two. -/
theorem duplicated (dup : 2 ≤ occurrences 0 b) (only : redexes (inst b u) = 1) :
    redexes u = 0 := by
  have count : 2 * redexes u ≤ redexes (inst b u) :=
    Nat.le_trans (Nat.mul_le_mul_right _ dup) (copies b (one u) 0)
  omega

private theorem once (linear : occurrences 0 b = 1)
    (low : F1.Typable (inst b u)) : F1.Typable (.app (.lam b) u) := by
  obtain ⟨d,g,t,first,wf,ht⟩ := low
  exact ⟨d,g,t,first,wf,reverse_step (.beta b u linear) ht wf⟩

private theorem after_head (used : 0 < occurrences 0 b)
    (oneRedex : redexes (inst b u) = 1) (t : Hit c a (inst b u) w)
    (use : 0 < occurrences 0 c) (nf : redexes w = 0) :
    F1.Typable (.app (.lam b) u) := by
  by_cases linear : occurrences 0 b = 1
  · exact once linear (single t use nf)
  by_cases normal : redexes b = 0
  · have nu := duplicated (b := b) (by omega) oneRedex
    exact CriticalPositiveCall.created normal nu oneRedex t nf
  exact CriticalPositiveBody.existing used (by omega) oneRedex t use nf

private theorem at_head (b u : Term) (vs : List Term) :
    Goal (Splice.apps (.app (.lam b) u) vs) := by
  intro f v n c a w s pos t use nf
  rcases CriticalPositiveHead.separate s pos t use nf with typed | ⟨eq,used,only⟩
  · exact typed
  rw [← CriticalSpine.contract] at eq
  subst n
  exact CriticalSpine.reflect (after_head (Nat.lt_of_lt_of_le used (used_inside b vs)) only t use nf)

/-- Q181. A positive two-step path to full β-normal form is sufficient
for F₁ typability of the original raw term. There is no source premise. -/
theorem typable (s : Hit f v m n) (pos : 0 < occurrences 0 f)
    (t : Hit c a n w) (use : 0 < occurrences 0 c) (nf : redexes w = 0) :
    F1.Typable m :=
  reduce_to_head at_head m s pos t use nf

/-- Q179. Every such path from a critical term must leave another redex. -/
theorem critical (h : CriticalHead.Critical m)
    (s : Hit f v m n) (pos : 0 < occurrences 0 f)
    (t : Hit c a n w) (use : 0 < occurrences 0 c) : 0 < redexes w :=
  Nat.pos_of_ne_zero (fun nf => h.fails (typable s pos t use nf))

/-- On any two-step path to a full normal form from a critical term,
at least one of the selected contractions must erase its argument. -/
theorem erases (h : CriticalHead.Critical m) (s : Hit f v m n)
    (t : Hit c a n w) (nf : redexes w = 0) :
    occurrences 0 f = 0 ∨ occurrences 0 c = 0 := by
  by_cases first : occurrences 0 f = 0
  · exact .inl first
  by_cases second : occurrences 0 c = 0
  · exact .inr second
  have := critical h s (by omega) t (by omega)
  omega

end FrontierResearch.Lowering.CriticalPositive
