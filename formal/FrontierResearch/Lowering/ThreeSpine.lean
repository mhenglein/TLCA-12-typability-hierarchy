import FrontierResearch.Lowering.ThreeCore
import FrontierResearch.Lowering.CriticalSpine

/-! Move the trailing arguments inside the head redex. The new
application can use a delayed contraction in the body to reach exactly
the old first-round target, even if moving creates another redex. -/
namespace FrontierResearch.Lowering.ThreeSpine
open Problem5 Problem5.Omega Subject FixedOperator SingleRedex
open CriticalSpine (inside contract)
open Sweep (step Path run)
open NormalHead (Develop)
open ThreeCore (Copies Redex Last Early AnyType Hard)
open ThreeUniform (Uniform)
open ProbeSingleLocal (AtDepth)

theorem uses (b : Term) (vs : List Term) : occurrences 0 (inside b vs) = occurrences 0 b := by
  induction vs generalizing b with
  | nil => rfl
  | cons v vs ih =>
    have zero : occurrences 0 (rename Nat.succ v) = 0 :=
      RelevantSupport.occurrences_lift (.var 1) (fun _ => v)
    change occurrences 0 (inside (.app b (rename Nat.succ v)) vs) = _
    rw [ih,occurrences,zero,Nat.add_zero]

private theorem shifted (v : Term) (r : Nat → Nat) (bound : ∀ i, r i ≤ i+1) :
    freeWidth (rename r v) ≤ freeWidth v + 1 := by
  induction v generalizing r with
  | var i => exact Nat.succ_le_succ (bound i)
  | lam b ih =>
    have under : ∀ i, upRen r i ≤ i+1 := by
      rintro (_|i)
      · exact Nat.zero_le _
      · exact Nat.succ_le_succ (bound i)
    have h := ih _ under
    simp only [rename,freeWidth]; omega
  | app f a l t =>
    have i := l _ bound
    have j := t _ bound
    simp only [rename,freeWidth]; omega

private theorem scope (b a : Term) (vs : List Term) :
    freeWidth (.app (.lam (inside b vs)) a) ≤ freeWidth (Splice.apps (.app (.lam b) a) vs) := by
  suffices ∀ f, freeWidth (.app (.lam b) a) ≤ freeWidth f →
      freeWidth (.app (.lam (inside b vs)) a) ≤ freeWidth (Splice.apps f vs) from
    this _ (Nat.le_refl _)
  induction vs generalizing b with
  | nil => exact fun _ h => h
  | cons v vs ih =>
    intro f le
    apply ih (.app b (rename Nat.succ v)) (.app f v)
    have h := shifted v Nat.succ (fun _ => Nat.le_refl _)
    simp only [freeWidth] at le ⊢
    omega

private theorem spine (f a : Term) (vs : List Term) :
    step (Splice.apps (.app f a) vs) = Splice.apps (step (.app f a)) (vs.map step) := by
  induction vs generalizing f a with
  | nil => rfl
  | cons v vs ih =>
    change step (Splice.apps (.app (.app f a) v) vs) =
      Splice.apps (.app (step (.app f a)) (step v)) (vs.map step)
    rw [ih]
    rfl

private theorem develop_inside (d : Develop b B) (vs : List Term) :
    Develop (inside b vs) (inside B (vs.map step)) := by
  induction vs generalizing b B with
  | nil => exact d
  | cons v vs ih =>
    exact ih (.app d (RoundPairTyping.dev_rename (Sweep.develops v) Nat.succ))

/-- The full original first step can be replayed in the moved term. -/
theorem join (pos : 0 < occurrences 0 b) (a : Term) (vs : List Term) :
    Develop (.app (.lam (inside b vs)) a) (step (Splice.apps (.app (.lam b) a) vs)) := by
  have keep := Nat.lt_of_lt_of_le pos (Sweep.grows (Sweep.develops b) 0)
  rw [spine,step,if_pos keep,← contract]
  exact .beta (develop_inside (Sweep.develops _) _) (Sweep.develops _) (by rwa [uses])

theorem move (path : Path (k+1) (Splice.apps (.app (.lam b) a) vs) w)
    (nf : redexes w = 0) (pos : 0 < occurrences 0 b) :
    Path (k+1) (.app (.lam (inside b vs)) a) w := by
  obtain ⟨n,s,rest⟩ := path
  exact ⟨_,join pos a vs,Sweep.strip rest nf (Sweep.triangle s)⟩

theorem reflect (h : Uniform (.app (.lam (inside b vs)) a) w) :
    Uniform (Splice.apps (.app (.lam b) a) vs) w := by
  intro d g wf size good
  exact CriticalSpine.reflect_exact (h wf (Nat.le_trans (scope b a vs) size) good)

private theorem at_head (vs : List Term) :
    AtDepth b a 0 (Splice.apps (.app (.lam b) a) vs) (Splice.apps (inst b a) vs) := by
  suffices ∀ {m n}, AtDepth b a 0 m n → AtDepth b a 0 (Splice.apps m vs) (Splice.apps n vs) from
    this .beta
  induction vs with
  | nil => exact fun h => h
  | cons _ _ ih => exact fun h => ih (.left h)

/-- The bare application needs three rounds, duplicates the argument
and has a nonvariable operand. This does not require a typing. -/
def Bare (b a w : Term) :=
  Path 3 (.app (.lam b) a) w ∧ redexes w = 0 ∧
    redexes (run 2 (.app (.lam b) a)) ≠ 0 ∧
    2 ≤ occurrences 0 b ∧ ∀ i, a ≠ .var i

private theorem bare_or_done (p : Path 3 (Splice.apps (.app (.lam b) a) vs) w)
    (nf : redexes w = 0) (many : 2 ≤ occurrences 0 b) (arg : ∀ i, a ≠ .var i) :
    Bare (inside b vs) a w ∨ Uniform (.app (.lam (inside b vs)) a) w := by
  have q := move p nf (by omega)
  by_cases small : redexes (run 2 (.app (.lam (inside b vs)) a)) = 0
  · exact .inr (ThreeCore.two_good q nf small)
  · exact .inl ⟨q,nf,small,by rwa [uses],arg⟩

/-- No trailing arguments or surrounding syntax are needed in the
uniform question. Only the root contractum needs a typing premise. -/
theorem exact_iff : ThreeUniform.Exact 3 ↔
    ∀ {b a w}, Bare b a w → Uniform (inst b a) w → Uniform (.app (.lam b) a) w := by
  constructor
  · intro h b a w bare _
    exact ThreeUniform.uniform_iff.mp h bare.1 bare.2.1
  · intro solve
    apply ThreeCore.exact_iff.mpr
    intro m w last dup early
    obtain ⟨b,a,vs,rfl⟩ := ThreeCore.early_redex early
    have hit := (at_head (b := b) (a := a) vs).hit
    obtain ⟨many,arg⟩ := dup hit
    have done : Uniform (inst (inside b vs) a) w := by
      rw [contract]
      intro d g wf width good
      exact last.2.2.2.2 hit.step wf width good
    intro d g wf width good
    rcases bare_or_done last.1 last.2.1 many arg with core|typed
    · exact reflect (solve core done) wf width good
    · exact reflect typed wf width good

private theorem no_local (m : Term) (p : Nat → Prop) (none : ∀ i, ¬ p i) :
    ProbeSingleLocal.passive p m := by
  induction m generalizing p with
  | var => trivial
  | lam _ ih =>
    apply ih
    rintro (_|i)
    · exact id
    · exact none i
  | app _ _ l r => exact ⟨fun i _ => none i,l _ none,r _ none⟩

/-- In the existential question a normal operand can even be
required to be a lambda. The contractum may have any F₁ type. -/
theorem typable_iff : (∀ m, SelfSteps.Three m → F1.Typable m) ↔
    ∀ {b a w}, Bare b a w → (redexes a = 0 → ∃ c, a = .lam c) →
      F1.Typable (inst b a) → F1.Typable (.app (.lam b) a) := by
  constructor
  · intro h b a w bare _ _
    exact h _ (Sweep.three_iff.mp (Sweep.normal_iff.mpr ⟨_,bare.1,bare.2.1⟩))
  · intro solve
    apply ThreeCore.typable_iff.mpr
    intro m w last hard head
    obtain ⟨b,a,vs,rfl⟩ := head
    have hit := at_head (b := b) (a := a) vs
    obtain ⟨many,arg,locality⟩ := hard hit
    apply CriticalSpine.reflect
    rcases bare_or_done last.1 last.2.1 many arg with core|typed
    · apply solve core
      · intro nf
        rcases locality nf with call|⟨_,abstraction⟩
        · exact (call (no_local a _ (fun i => Nat.not_lt_zero i))).elim
        · exact abstraction
      · rw [contract]
        exact last.2.2.2.2 hit.hit.step
    · have ok := ThreeUniform.standard typed last.2.1
      refine ⟨[],_,_,trivial,?_,ok⟩
      intro t mem
      rw [(List.mem_replicate.mp mem).2]
      exact .all (.var rfl)

end FrontierResearch.Lowering.ThreeSpine
