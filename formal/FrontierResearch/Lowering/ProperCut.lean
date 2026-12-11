import FrontierResearch.Lowering.ScopeProbe
import FrontierResearch.Lowering.BinderMaps

/-! A proper subtree can be lifted out of its surrounding binders exactly
when it uses none of those binders. Test this on the original Fω syntax. -/
namespace FrontierResearch.Lowering.ProperCut
open Problem5 Problem5.Omega FiniteClients ConversionCore

private def under (p : Nat → Bool) : Nat → Bool
  | 0 => true
  | i + 1 => p i

/-- Test a predicate on every free index of a type. Binders inside the type
have their ordinary scope and impose no condition on their own variable. -/
def allFree (p : Nat → Bool) : Ty → Bool
  | .var i => p i
  | .arr a b | .app a b => allFree p a && allFree p b
  | .all _ b | .abs _ b => allFree (under p) b

theorem allFree_rename (t : Ty) (p : Nat → Bool) (r : Nat → Nat) :
    allFree p (t.rename r) = allFree (fun i => p (r i)) t := by
  induction t generalizing p r with
  | var => rfl
  | arr _ _ l h | app _ _ l h => simp only [Ty.rename,allFree,l,h]
  | all _ _ ih | abs _ _ ih =>
    simp only [Ty.rename,allFree,ih]
    congr 1
    funext i; cases i <;> rfl

theorem allFree_subst (t : Ty) (p : Nat → Bool) (s : Nat → Ty) :
    allFree p (t.subst s) = allFree (fun i => allFree p (s i)) t := by
  induction t generalizing p s with
  | var => rfl
  | arr _ _ l h | app _ _ l h => simp only [Ty.subst,allFree,l,h]
  | all _ _ ih | abs _ _ ih =>
    simp only [Ty.subst,allFree,ih]
    congr 1
    funext i
    cases i with
    | zero => rfl
    | succ i => exact allFree_rename (s i) (under p) Nat.succ

private theorem everywhere (t : Ty) : allFree (fun _ => true) t = true := by
  induction t with
  | var => rfl
  | arr _ _ l h | app _ _ l h => simp only [allFree,l,h,Bool.and_self]
  | all _ _ ih | abs _ _ ih =>
    have eq : under (fun _ => true) = fun _ => true := by funext i; cases i <;> rfl
    simpa only [allFree,eq] using ih

/-- Indices smaller than depth name the intervening binders. -/
def movable (depth : Nat) (t : Ty) := allFree (fun i => decide (depth ≤ i)) t

private theorem lifted (n i : Nat) (s : Nat → Ty) :
    movable n (liftSubN n s i) = decide (n ≤ i) := by
  induction n generalizing i with
  | zero => simpa only [movable, liftSubN, Nat.zero_le, decide_true] using everywhere (s i)
  | succ n ih =>
    cases i with
    | zero => rfl
    | succ i =>
      change allFree _ ((liftSubN n s i).rename Nat.succ) = _
      simp only [allFree_rename, Nat.succ_le_succ_iff]
      exact ih i

/-- Changing any outer variables preserves the cut decision in both directions.
This includes arbitrary terms under nested constructor and universal binders. -/
theorem movable_subst (t : Ty) (n : Nat) (s : Nat → Ty) :
    movable n (t.subst (liftSubN n s)) = movable n t := by
  unfold movable
  rw [allFree_subst]
  exact congrArg (fun p => allFree p t) (funext (fun i => lifted n i s))

private theorem agree (t : Ty) (p : Nat → Bool) (h : allFree p t = true)
    {s u : Nat → Ty} (eq : ∀ i, p i = true → s i = u i) : t.subst s = t.subst u := by
  induction t generalizing p s u with
  | var i => exact eq i h
  | arr _ _ l r | app _ _ l r =>
    have both := Bool.and_eq_true_iff.mp h
    simp only [Ty.subst,l p both.1 eq,r p both.2 eq]
  | all _ _ ih | abs _ _ ih =>
    simp only [Ty.subst]
    congr 1
    apply ih (under p) h
    intro i hi
    cases i with
    | zero => rfl
    | succ i => exact congrArg (Ty.rename Nat.succ) (eq i hi)

private theorem tail (ks : List Kind) (i : Nat) : ScopeProbe.strip ks (ks.length + i) = .var i := by
  induction ks with
  | nil => simp [ScopeProbe.strip]
  | cons k ks ih => simpa [Nat.succ_add,ScopeProbe.strip] using ih

/-- Closing the intervening variables and shifting the result back is an
exact syntactic inverse on every movable subtree. -/
theorem reinsert {ks : List Kind} (ok : movable ks.length t = true) :
    (t.subst (ScopeProbe.strip ks)).rename (ks.length + ·) = t := by
  rw [tyRS]
  apply Eq.trans _ (tyIdentity t)
  apply agree t _ ok
  intro i hi
  have le : ks.length ≤ i := of_decide_eq_true hi
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le le
  rw [tail]
  rfl

/-- The check recovers a well-kinded term in the original outer context.
Putting it back at its old depth gives exactly the original raw syntax. -/
theorem extract (kt : HasKind (ks ++ ctx) t k) (ok : movable ks.length t = true) :
    ∃ b, HasKind ctx b k ∧ b.rename (ks.length + ·) = t :=
  ⟨_,LocalKinding.kind_subst kt (ScopeProbe.strip_valid ks),reinsert ok⟩

theorem movable_iff (kt : HasKind (ks ++ ctx) t k) :
    movable ks.length t = true ↔ ∃ b, HasKind ctx b k ∧ b.rename (ks.length + ·) = t := by
  refine ⟨extract kt,?_⟩
  rintro ⟨b,_,rfl⟩
  simpa [movable,allFree_rename] using everywhere b

/-- The extracted child itself commutes with an arbitrary outer substitution.
This lets a recursive decomposition continue with exactly the same child at
the root of the next operation. -/
theorem extract_subst (kt : HasKind (ks ++ d) t k) (ok : movable ks.length t = true) (s : Nat → Ty) :
    (t.subst (liftSubN ks.length s)).subst (ScopeProbe.strip ks) =
      (t.subst (ScopeProbe.strip ks)).subst s := by
  obtain ⟨b,_,rfl⟩ := extract kt ok
  have cut (x : Ty) : (x.rename (ks.length + ·)).subst (ScopeProbe.strip ks) = x := by
    rw [tySR,show (fun i => ScopeProbe.strip ks (ks.length + i)) = Ty.var from funext (tail ks),tyIdentity]
  have shift : (b.rename (ks.length + ·)).subst (liftSubN ks.length s) =
      (b.subst s).rename (ks.length + ·) := by
    rw [tySR,tyRS]
    congr 1; funext i
    rw [liftSubN_at,BinderMaps.shift_eq]
  rw [shift,cut,cut]

/-- A well-kinded subtree has the same kind and the same eligibility after
substituting into the outer context. The subtree can have any result kind. -/
def eligible (locals ambient : List Kind) (t : Ty) :=
  (ProducersReadback.infer (locals ++ ambient) t == some .star) && movable locals.length t

theorem eligible_subst (kt : HasKind (locals ++ d) t k) (valid : LocalSubstitution.Valid d e s) :
    eligible locals e (t.subst (liftSubN locals.length s)) = eligible locals d t := by
  have after := LocalKinding.kind_subst kt (BinderMaps.lift_validN locals valid)
  simp only [eligible,ProducersReadback.infer_iff.mpr kt,ProducersReadback.infer_iff.mpr after,movable_subst]

end FrontierResearch.Lowering.ProperCut
