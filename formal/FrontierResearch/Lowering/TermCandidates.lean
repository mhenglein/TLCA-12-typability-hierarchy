import FrontierResearch.Lowering.VariableSpine

/-! Reducibility candidates for weak normalization of raw terms.
A term in a candidate reaches a full beta-normal form. The interpretation of
an arrow allows any renaming of the function before it receives its argument.
This is used when a term crosses a lambda binder in an open context. -/
namespace FrontierResearch.Lowering.TermCandidates
open Problem5 Subject SingleRedex

private theorem rename_rename (m : Term) (r s : Nat → Nat) :
    rename s (rename r m) = rename (fun i => s (r i)) m := by
  induction m generalizing r s with
  | var => rfl
  | app _ _ f u => simp [rename, f, u]
  | lam _ ih =>
    simp only [rename, ih, Term.lam.injEq]
    congr 1
    funext i
    cases i <;> rfl

private theorem subst_rename (m : Term) (r : Nat → Nat) (s : Nat → Term) :
    subst s (rename r m) = subst (fun i => s (r i)) m := by
  induction m generalizing r s with
  | var => rfl
  | app _ _ f u => simp [rename, subst, f, u]
  | lam _ ih =>
    simp only [rename, subst, ih, Term.lam.injEq]
    congr 1
    funext i
    cases i <;> rfl

private theorem rename_subst (m : Term) (s : Nat → Term) (r : Nat → Nat) :
    rename r (subst s m) = subst (fun i => rename r (s i)) m := by
  induction m generalizing r s with
  | var => rfl
  | app _ _ f u => simp [rename, subst, f, u]
  | lam _ ih =>
    simp only [rename, subst, ih, Term.lam.injEq]
    congr 1
    funext i
    cases i with
    | zero => rfl
    | succ i => simp [lift, rename_rename, upRen]

private theorem subst_subst (m : Term) (r s : Nat → Term) :
    subst s (subst r m) = subst (fun i => subst s (r i)) m := by
  induction m generalizing r s with
  | var => rfl
  | app _ _ f u => simp [subst, f, u]
  | lam _ ih =>
    simp only [subst, ih, Term.lam.injEq]
    congr 1
    funext i
    cases i with
    | zero => rfl
    | succ i => simp [lift, subst_rename, rename_subst]

private theorem rename_inst (m u : Term) (r : Nat → Nat) :
    rename r (inst m u) = inst (rename (upRen r) m) (rename r u) := by
  simp only [inst, rename_subst, subst_rename]
  congr 1
  funext i
  cases i <;> rfl

private theorem rename_step (h : Step m n) (r : Nat → Nat) :
    Step (rename r m) (rename r n) := by
  induction h generalizing r with
  | beta m u => rw [rename_inst]; exact .beta _ _
  | lam _ ih => exact .lam (ih (upRen r))
  | left _ ih => exact .left (ih r)
  | right _ ih => exact .right (ih r)

private theorem rename_steps (h : Steps m n) (r : Nat → Nat) :
    Steps (rename r m) (rename r n) := by
  induction h with
  | refl => exact .refl _
  | cons step _ ih => exact .cons (rename_step step r) ih

/-- A finite ordinary beta path reaches a term with zero redexes everywhere. -/
def Normalizes (m : Term) : Prop := ∃ n, Steps m n ∧ redexes n = 0

private theorem normalizes_rename (h : Normalizes m) (r : Nat → Nat) :
    Normalizes (rename r m) := by
  obtain ⟨n, path, normal⟩ := h
  exact ⟨_, rename_steps path r, (VariableSpine.redexes_rename n r).trans normal⟩

private theorem normalizes_expand (step : Step m n) (h : Normalizes n) : Normalizes m := by
  obtain ⟨z, path, normal⟩ := h
  exact ⟨z, .cons step path, normal⟩

/-- A free head variable applied to any number of weakly normalizing terms. -/
inductive Spine : Term → Prop where
  | var : Spine (.var i)
  | app : Spine f → Normalizes u → Spine (.app f u)

private theorem Spine.normal (h : Spine m) :
    ∃ n, Steps m n ∧ redexes n = 0 ∧ NormalSpine.Neutral n := by
  induction h with
  | var => exact ⟨_, .refl _, rfl, .var⟩
  | app _ hu ih =>
    obtain ⟨f, flow, fn, neutral⟩ := ih
    obtain ⟨u, arg, un⟩ := hu
    refine ⟨.app f u, flow.under_app arg, ?_, .app neutral⟩
    cases neutral <;> change 0 + redexes _ + redexes u = 0 <;> rw [fn, un]

private theorem Spine.renamed (h : Spine m) (r : Nat → Nat) : Spine (rename r m) := by
  induction h with
  | var => exact .var
  | app _ hu ih => exact .app ih (normalizes_rename hu r)

structure Candidate where
  holds : Term → Prop
  normalizes : ∀ {m}, holds m → Normalizes m
  neutral : ∀ {m}, Spine m → holds m
  expand : ∀ {m n}, Step m n → holds n → holds m
  renamed : ∀ {m}, holds m → ∀ r, holds (rename r m)

def base : Candidate where
  holds := Normalizes
  normalizes := id
  neutral h := by obtain ⟨z, p, n, _⟩ := h.normal; exact ⟨z,p,n⟩
  expand := normalizes_expand
  renamed := normalizes_rename

def arrow (a b : Candidate) : Candidate where
  holds m := Normalizes m ∧ ∀ r u, a.holds u → b.holds (.app (rename r m) u)
  normalizes := And.left
  neutral h := by
    refine ⟨base.neutral h, fun r u hu => b.neutral (.app (h.renamed r) (a.normalizes hu))⟩
  expand step h := ⟨normalizes_expand step h.1,
    fun r u hu => b.expand (.left (rename_step step r)) (h.2 r u hu)⟩
  renamed h r := by
    refine ⟨normalizes_rename h.1 r, fun s u hu => ?_⟩
    rw [rename_rename]
    exact h.2 _ u hu

def intersect {α : Type} (point : α) (family : α → Candidate) : Candidate where
  holds m := ∀ x, (family x).holds m
  normalizes h := (family point).normalizes (h point)
  neutral h x := (family x).neutral h
  expand step h x := (family x).expand step (h x)
  renamed h r x := (family x).renamed (h x) r

/-- Extend a term substitution by one realizer and rename its other terms. -/
def extend (s : Nat → Term) (r : Nat → Nat) (u : Term) : Nat → Term
  | 0 => u
  | i+1 => rename r (s i)

private theorem contract_body (m : Term) (s : Nat → Term) (r : Nat → Nat) (u : Term) :
    inst (rename (upRen r) (subst (lift s) m)) u = subst (extend s r u) m := by
  simp only [inst, subst_rename, subst_subst]
  congr 1
  funext i
  cases i with
  | zero => rfl
  | succ i =>
    simp only [lift, subst_rename, upRen, one, extend]
    exact VariableSpine.subst_vars _ _

/-- Valid substitution for the body gives a realizer for the original lambda. -/
theorem abstraction (m : Term) (s : Nat → Term) (a b : Candidate)
    (body : ∀ r u, a.holds u → b.holds (subst (extend s r u) m)) :
    (arrow a b).holds (subst s (.lam m)) := by
  constructor
  · have vars : extend s Nat.succ (.var 0) = lift s := by funext i; cases i <;> rfl
    have inner := b.normalizes (body Nat.succ (.var 0) (a.neutral .var))
    rw [vars] at inner
    obtain ⟨z, path, normal⟩ := inner
    exact ⟨.lam z, path.under_lam, normal⟩
  · intro r u hu
    apply b.expand (Step.beta _ _)
    rw [contract_body]
    exact body r u hu

theorem application (hf : (arrow a b).holds f) (hu : a.holds u) : b.holds (.app f u) := by
  simpa only [rename_id] using hf.2 id u hu

end FrontierResearch.Lowering.TermCandidates
