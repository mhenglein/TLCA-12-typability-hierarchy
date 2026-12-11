import FrontierResearch.Lowering.VariableSpine

/-! Reducibility candidates for strong normalization of unannotated terms.
Candidates contain variables, stay closed under reduction and renaming,
and admit a non-lambda if every immediate reduct belongs. At an arrow the
function may be renamed before application, so open terms work under binders. -/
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

theorem subst_rename (m : Term) (r : Nat → Nat) (s : Nat → Term) :
    subst s (rename r m) = subst (fun i => s (r i)) m := by
  induction m generalizing r s with
  | var => rfl
  | app _ _ f u => simp [rename, subst, f, u]
  | lam _ ih =>
    simp only [rename, subst, ih, Term.lam.injEq]
    congr 1
    funext i
    cases i <;> rfl

theorem rename_subst (m : Term) (s : Nat → Term) (r : Nat → Nat) :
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

theorem subst_subst (m : Term) (r s : Nat → Term) :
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

private theorem normalizes_expand (step : Step m n) (h : Normalizes n) : Normalizes m := by
  obtain ⟨z, path, normal⟩ := h
  exact ⟨z, .cons step path, normal⟩

/-- Strong normalization means all one-step reductions are well founded. -/
abbrev Strong (m : Term) := Acc (fun n m => Step m n) m

private theorem step_from_rename (m : Term) (r : Nat → Nat) (step : Step (rename r m) n) :
    ∃ z, Step m z ∧ n = rename r z := by
  induction m generalizing r n with
  | var i => cases step
  | lam b ih =>
    cases step with
    | lam inner =>
      obtain ⟨z,st,rfl⟩ := ih _ inner
      exact ⟨.lam z,.lam st,rfl⟩
  | app f u ihf ihu =>
    change Step (.app (rename r f) (rename r u)) n at step
    generalize eq : rename r f = h at step
    cases step with
    | beta b _ =>
      cases f with
      | var | app => cases eq
      | lam c =>
        cases eq
        exact ⟨_, .beta c u, (rename_inst c u r).symm⟩
    | left inner =>
      obtain ⟨z,st,rfl⟩ := ihf r (eq ▸ inner)
      exact ⟨.app z u,.left st,rfl⟩
    | right inner =>
      obtain ⟨z,st,rfl⟩ := ihu r inner
      exact ⟨.app f z,.right st,by rw [← eq]; rfl⟩

private theorem strong_rename (h : Strong m) (r : Nat → Nat) : Strong (rename r m) := by
  induction h with
  | intro m _ ih =>
    apply Acc.intro
    intro n step
    obtain ⟨z,st,rfl⟩ := step_from_rename m r step
    exact ih z st

private theorem strong_lam (h : Strong b) : Strong (.lam b) := by
  induction h with
  | intro b _ ih =>
    apply Acc.intro
    intro n step
    cases step with | lam inner => exact ih _ inner

private theorem normal_if_stopped (m : Term) (stop : ∀ n, ¬ Step m n) : redexes m = 0 := by
  induction m with
  | var => rfl
  | lam b ih => exact ih (fun n st => stop _ (.lam st))
  | app f u ihf ihu =>
    have fn := ihf (fun n st => stop _ (.left st))
    have un := ihu (fun n st => stop _ (.right st))
    cases f with
    | lam b => exact (stop _ (.beta b u)).elim
    | var | app => change 0 + redexes _ + redexes u = 0; rw [fn,un]

theorem Strong.normalizes (h : Strong m) : Normalizes m := by
  induction h with
  | intro m _ ih =>
    classical
    by_cases existsStep : ∃ n, Step m n
    · obtain ⟨n,step⟩ := existsStep
      exact normalizes_expand step (ih n step)
    · exact ⟨m,.refl _,normal_if_stopped m (fun n st => existsStep ⟨n,st⟩)⟩

private theorem subst_inst (b u : Term) (s : Nat → Term) :
    subst s (inst b u) = inst (subst (lift s) b) (subst s u) := by
  simp only [inst,subst_subst]
  congr 1
  funext i
  cases i with
  | zero => rfl
  | succ i =>
    simp only [one,subst,lift,subst_rename]
    exact ((VariableSpine.subst_vars (s i) id).trans (rename_id _)).symm

/-- Simultaneous capture-avoiding substitution preserves a raw β-step. -/
theorem subst_step (h : Step m n) (s : Nat → Term) : Step (subst s m) (subst s n) := by
  induction h generalizing s with
  | beta b u => rw [subst_inst]; exact .beta _ _
  | lam _ ih => exact .lam (ih (lift s))
  | left _ ih => exact .left (ih s)
  | right _ ih => exact .right (ih s)

private theorem subst_steps_pointwise (b : Term) {s t : Nat → Term} (moves : ∀ i, Steps (s i) (t i)) :
    Steps (subst s b) (subst t b) := by
  induction b generalizing s t with
  | var => exact moves _
  | app f u ihf ihu => exact (ihf moves).under_app (ihu moves)
  | lam b ih =>
    apply (ih (s := lift s) (t := lift t) _).under_lam
    intro i
    cases i with
    | zero => exact .refl _
    | succ j => exact rename_steps (moves j) Nat.succ

def NonLambda : Term → Prop
  | .lam _ => False
  | _ => True

structure Candidate where
  holds : Term → Prop
  strong : ∀ {m}, holds m → Strong m
  reduce : ∀ {m n}, Step m n → holds m → holds n
  expand_neutral : ∀ {m}, NonLambda m → (∀ n, Step m n → holds n) → holds m
  renamed : ∀ {m}, holds m → ∀ r, holds (rename r m)

theorem Candidate.variable (a : Candidate) (i : Nat) : a.holds (.var i) :=
  a.expand_neutral trivial (by intro _ st; cases st)

private theorem Candidate.steps (a : Candidate) (path : Steps m n) : a.holds m → a.holds n := by
  induction path with
  | refl => exact id
  | cons step _ ih => exact fun h => ih (a.reduce step h)

def base : Candidate where
  holds := Strong
  strong := id
  reduce step h := h.inv step
  expand_neutral _ next := .intro _ next
  renamed := strong_rename

private theorem neutral_reducts_renamed (sn : Strong m)
    (safe : ∀ n, Steps m n → NonLambda n) (r : Nat → Nat) :
    ∀ n, Steps (rename r m) n → NonLambda n := by
  induction sn with
  | intro m _ ih =>
    intro n path
    cases path with
    | refl =>
      have h := safe m (.refl m)
      cases m <;> exact h
    | cons step rest =>
      obtain ⟨z, st, rfl⟩ := step_from_rename m r step
      exact ih z st (fun t p => safe t (.cons st p)) _ rest

/-- The least candidate consists exactly of the strongly normalizing
subjects whose reducts, including the subject itself, never start with λ. -/
def least : Candidate where
  holds m := Strong m ∧ ∀ n, Steps m n → NonLambda n
  strong h := h.1
  reduce step h := ⟨h.1.inv step, fun n path => h.2 n (.cons step path)⟩
  expand_neutral head next := by
    refine ⟨.intro _ (fun z st => (next z st).1), ?_⟩
    intro z path
    cases path with
    | refl => exact head
    | cons st rest => exact (next _ st).2 z rest
  renamed h r := ⟨strong_rename h.1 r, neutral_reducts_renamed h.1 h.2 r⟩

theorem least_iff_all : least.holds m ↔ ∀ a : Candidate, a.holds m := by
  constructor
  · rintro ⟨sn, safe⟩ a
    induction sn with
    | intro m _ ih =>
      exact a.expand_neutral (safe m (.refl m))
        (fun n st => ih n st (fun z path => safe z (.cons st path)))
  · exact fun h => h least

private theorem arrow_neutral (a b : Candidate) (head : NonLambda m)
    (all : ∀ n, Step m n → Strong n ∧ ∀ r u, a.holds u → b.holds (.app (rename r n) u))
    (r : Nat → Nat) {u : Term} (arg : Strong u) (good : a.holds u) :
    b.holds (.app (rename r m) u) := by
  induction arg with
  | intro u _ ih =>
    apply b.expand_neutral (m := .app (rename r m) u) trivial
    intro n step
    generalize eq : rename r m = f at step
    cases step with
    | beta body _ => cases m <;> simp_all [NonLambda,rename]
    | left inner =>
      obtain ⟨z,st,rfl⟩ := step_from_rename m r (eq ▸ inner)
      exact (all z st).2 r u good
    | right inner =>
      rw [← eq]
      exact ih _ inner (a.reduce inner good)

def arrow (a b : Candidate) : Candidate where
  holds m := Strong m ∧ ∀ r u, a.holds u → b.holds (.app (rename r m) u)
  strong := And.left
  reduce step h := ⟨h.1.inv step,fun r u hu => b.reduce (.left (rename_step step r)) (h.2 r u hu)⟩
  expand_neutral head all := ⟨.intro _ (fun n st => (all n st).1),
    fun r u hu => arrow_neutral a b head all r (a.strong hu) hu⟩
  renamed h r := by
    refine ⟨strong_rename h.1 r, fun s u hu => ?_⟩
    rw [rename_rename]
    exact h.2 _ u hu

def intersect {α : Type} (point : α) (family : α → Candidate) : Candidate where
  holds m := ∀ x, (family x).holds m
  strong h := (family point).strong (h point)
  reduce step h x := (family x).reduce step (h x)
  expand_neutral head all x := (family x).expand_neutral head (fun z st => all z st x)
  renamed h r x := (family x).renamed (h x) r

/-- Reintroduce the root redex. Reductions inside its body or argument are
smaller in their respective strong-normalization proofs. -/
private theorem beta_expand (a : Candidate) (hb : Strong b) (hu : Strong u)
    (typed : a.holds (inst b u)) : a.holds (.app (.lam b) u) := by
  induction hb generalizing u with
  | intro b _ bodyIH =>
    induction hu with
    | intro u sub argIH =>
      apply a.expand_neutral (m := .app (.lam b) u) trivial
      intro n step
      cases step with
      | beta => exact typed
      | left h =>
        cases h with
        | lam inner =>
          exact bodyIH _ inner (.intro _ sub) (a.reduce (subst_step inner (one u)) typed)
      | right inner =>
        apply argIH _ inner
        apply a.steps (m := inst b u) _ typed
        apply subst_steps_pointwise
        intro i
        cases i with
        | zero => exact .cons inner (.refl _)
        | succ i => exact .refl _

def extend (s : Nat → Term) (r : Nat → Nat) (u : Term) : Nat → Term
  | 0 => u
  | i+1 => rename r (s i)

private theorem contract_body (m : Term) (s : Nat → Term) (r : Nat → Nat) (u : Term) :
    inst (rename (upRen r) (subst (lift s) m)) u = subst (extend s r u) m := by
  simp only [inst,subst_rename,subst_subst]
  congr 1
  funext i
  cases i with
  | zero => rfl
  | succ i => simp only [lift,subst_rename,upRen,one,extend]; exact VariableSpine.subst_vars _ _

theorem abstraction (m : Term) (s : Nat → Term) (a b : Candidate)
    (body : ∀ r u, a.holds u → b.holds (subst (extend s r u) m)) :
    (arrow a b).holds (subst s (.lam m)) := by
  have vars : extend s Nat.succ (.var 0) = lift s := by funext i; cases i <;> rfl
  have inner := b.strong (body Nat.succ (.var 0) (a.variable 0))
  rw [vars] at inner
  refine ⟨strong_lam inner, fun r u hu => ?_⟩
  apply beta_expand b (strong_rename inner (upRen r)) (a.strong hu)
  rw [contract_body]
  exact body r u hu

theorem application (hf : (arrow a b).holds f) (hu : a.holds u) : b.holds (.app f u) := by
  simpa only [rename_id] using hf.2 id u hu

end FrontierResearch.Lowering.TermCandidates
