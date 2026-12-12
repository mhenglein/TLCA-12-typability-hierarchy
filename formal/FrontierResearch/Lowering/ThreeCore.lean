import FrontierResearch.Lowering.SweepStrong
import FrontierResearch.Lowering.ThreeUniform
import FrontierResearch.Lowering.ProbeSingleLocal

/-! Restrictions on a last failure, independently of any Fω typing. -/
namespace FrontierResearch.Lowering.ThreeCore
open Problem5 Problem5.Omega Subject SubjectPreservation FixedOperator SingleRedex
open NormalHead (Develop)
open ProbeSingleStep (Hit variable_restore)
open ProbeSingleLocal (AtDepth Required)
open FreeHeadLowering (bottom)
open CriticalDemands (context)
open ThreeUniform (Uniform standard)
open Sweep (Path run step)

/-- A beta step cannot introduce a new free index. -/
private theorem width_of (m : Term) (far : ∀ i, k ≤ i → occurrences i m = 0) :
    freeWidth m ≤ k := by
  induction m generalizing k with
  | var i =>
    apply Classical.byContradiction
    intro h
    have miss := far i (by simp only [freeWidth] at h; omega)
    simp [occurrences] at miss
  | lam b ih =>
    have body := ih (k := k+1) (fun i le => by
      cases i with
      | zero => omega
      | succ j => exact far j (by omega))
    simp only [freeWidth]
    omega
  | app f u l r =>
    exact Nat.max_le.mpr ⟨l (fun i le => (Nat.add_eq_zero_iff.mp (far i le)).1),
      r (fun i le => (Nat.add_eq_zero_iff.mp (far i le)).2)⟩

theorem scope (s : Step m n) : freeWidth n ≤ freeWidth m := by
  induction s with
  | beta b v =>
    apply width_of
    intro i le
    simp only [freeWidth] at le
    rw [RelevantSupport.occurrences_inst,OneUnusedSplice.no_far_use b (i+1) (by omega),
      OneUnusedSplice.no_far_use v i (by omega),Nat.zero_mul]
  | lam _ ih | left _ ih | right _ ih => simp only [freeWidth]; omega

/-- All current redexes duplicate nonvariables. A normal argument
must be a lambda or call a parameter bound outside this redex. -/
def Hard (m : Term) : Prop :=
  ∀ {b a k n}, AtDepth b a k m n →
    2 ≤ occurrences 0 b ∧ (∀ i, a ≠ .var i) ∧ (redexes a = 0 → Required k b a)

/-- A failure of a prescribed uniform type. The variable test is
context-independent. The local normal-operand test at depth zero
needs a separate argument when some declarations are protected. -/
def Copies (m : Term) : Prop :=
  ∀ {b a n}, Hit b a m n → 2 ≤ occurrences 0 b ∧ ∀ i, a ≠ .var i

private theorem copies_of_loss (pos : ∀ {b a n}, Hit b a m n → 0 < occurrences 0 b)
    (loss : ∀ {b a n}, Hit b a m n → ¬ ProbeSingleStep.Scoped m n) : Copies m := by
  intro b a n hit
  have used := pos hit
  refine ⟨?_,?_⟩
  · by_cases one : occurrences 0 b = 1
    · exact (loss hit (hit.lift (fun wf _ typed => PolymorphicExpansion.linear_beta one typed wf))).elim
    · omega
  · rintro i rfl
    exact loss hit (variable_restore hit)

private theorem hard_of_loss (dup : Copies m)
    (loss : ∀ {b a k n}, AtDepth b a k m n → ¬ ProbeSingleLocal.BackAt 0 m n) : Hard m := by
  intro b a k n hit
  obtain ⟨many,noVar⟩ := dup hit.hit
  refine ⟨many,noVar,?_⟩
  intro nf
  by_cases h : ProbeSingleLocal.passive (· < k) a
  · cases a with
    | var i => exact (noVar i rfl).elim
    | lam => exact .inr ⟨many,_,rfl⟩
    | app => exact (loss hit (ProbeSingleLocal.restore hit nf h (.inr ⟨_,_,rfl⟩))).elim
  · exact .inl h

private theorem wf (k : Nat) : WellFormed [] (context k) :=
  fun _ mem => (List.mem_replicate.mp mem).2 ▸ F1.HasKind.all (.var rfl)

private theorem outside (k : Nat) : ProbeSingleLocal.Outside (· < 0) (context k) := by
  intro i lt _
  simp [context] at lt
  simp [context,lt]

private theorem existential (h : Uniform m w) (nf : redexes w = 0) : F1.Typable m :=
  ⟨[],_,_,trivial,wf _,standard h nf⟩

private theorem arbitrary_back (back : ProbeSingleLocal.BackAt 0 m n)
    (typed : F1.Typable n) : F1.Typable m := by
  let k := max (freeWidth m) (freeWidth n)
  obtain ⟨t,h⟩ := CriticalHead.common_context typed (n := k) (Nat.le_max_right ..)
  have sz : freeWidth m ≤ (context k).length := by simp [context,k]; exact Nat.le_max_left ..
  exact ⟨[],_,_,trivial,wf k,back (wf k) sz (outside k) h⟩

/-- These are local tests on a proposed last failure. An immediate
component only has to pass when it has its own three-round path. -/
def Pass (P : Term → Term → Prop) (m : Term) :=
  ∀ {w}, Path 3 m w → redexes w = 0 → P m w

def BelowPass (P : Term → Term → Prop) (m : Term) :=
  ∀ {n}, CriticalHead.Below n m → Pass P n

def Early (m : Term) :=
  ∃ f a b, m = .app f a ∧ step f = .lam b

private theorem split_step (h : NestDepth.Neutral f) (a : Term) :
    step (.app f a) = .app (step f) (step a) := by
  cases f with
  | lam b => exact (h b rfl).elim
  | var | app => rw [step] <;> first | rfl | exact h

private theorem last_app (p : Path 3 (.app f a) w) (nf : redexes w = 0)
    (late : ¬ Early (.app f a)) (l : Pass Uniform f) (r : Pass Uniform a) : Uniform (.app f a) w := by
  have h : NestDepth.Neutral (step f) := fun b eq => late ⟨_,_,b,rfl,eq⟩
  have g : NestDepth.Neutral f := by
    rintro b rfl
    exact h _ rfl
  have final := Sweep.develops (step (step (.app f a)))
  change Develop _ (run 3 (.app f a)) at final
  rw [Sweep.optimal p nf,split_step g,split_step h] at final
  have pre {u v} (d : Develop (step (step u)) v) : Path 3 u v :=
    ⟨_,Sweep.develops _,_,Sweep.develops _,_,d,rfl⟩
  generalize eq : step (step f) = F at final
  have first : Develop (step f) F := eq ▸ Sweep.develops (step f)
  have op {v} (d : Develop F v) : Path 3 f v :=
    ⟨_,Sweep.develops _,_,first,_,d,rfl⟩
  intro d g wf width good
  cases final with
  | app f' a' =>
    obtain ⟨_,fn,arg⟩ := NestDepth.app_nf nf
    exact ThreeUniform.app (l (op f') fn) (r (pre a') arg) wf width good
  | beta b a used =>
    obtain ⟨fn,arg,_⟩ := RoundPairSupport.good_beta (e := fun _ => bottom) ⟨nf,by simp⟩ used
    exact ThreeUniform.apply_last (l (op (.lam b)) fn.1) (r (pre a) arg.1) used wf width good

private theorem peel (p : Path 3 (.lam b) w) :
    ∃ B, w = .lam B ∧ Path 3 b B := by
  obtain ⟨_,i,_,j,_,k,rfl⟩ := p
  cases i with | lam s =>
    cases j with | lam t =>
      cases k with | lam u =>
        exact ⟨_,rfl,_,s,_,t,_,u,rfl⟩

theorem early (path : Path 3 m w) (nf : redexes w = 0) (ok : BelowPass Uniform m)
    (bad : ¬ Uniform m w) : Early m := by
  cases m with
  | var i =>
    rw [← Sweep.optimal path nf] at bad
    exact (bad (ThreeUniform.var i)).elim
  | lam b =>
    obtain ⟨B,rfl,h⟩ := peel path
    exact (bad (ThreeUniform.lam (ok .body h nf))).elim
  | app f a =>
    exact Classical.byContradiction fun late =>
      bad (last_app path nf late (ok .function) (ok .argument))

private theorem free_step (h : FreeHeadLowering.freeHead 0 f = true) :
    FreeHeadLowering.freeHead 0 (step f) = true := by
  induction f with
  | var => exact h
  | lam => cases h
  | app f a ih _ =>
    have ne : NestDepth.Neutral f := by rintro b rfl; cases h
    rw [split_step ne]
    exact ih h

private theorem free_app (free : FreeHeadLowering.freeHead 0 f = true) (a : Term) (k : Nat) :
    run k (.app f a) = .app (run k f) (run k a) := by
  induction k generalizing f a with
  | zero => rfl
  | succ k ih =>
    have ne : NestDepth.Neutral f := by rintro b rfl; cases free
    rw [run,split_step ne,ih (free_step free)]
    rfl

def AnyType (m _w : Term) := F1.Typable m

private theorem free_case (free : FreeHeadLowering.freeHead 0 m = true) (p : Path 3 m w)
    (nf : redexes w = 0) (ok : BelowPass AnyType m) : F1.Typable m := by
  cases m with
  | lam => cases free
  | var i => exact CriticalHead.free_spine i [] (by simp)
  | app f a =>
    rw [← Sweep.optimal p nf,free_app (f := f) free] at nf
    obtain ⟨_,n1,n2⟩ := NestDepth.app_nf nf
    obtain ⟨j,h⟩ := FreeOperand.free_at_bottom (v := f) free (ok .function (Sweep.trace 3 f) n1)
    obtain ⟨t,arg⟩ := CriticalHead.common_context (ok .argument (Sweep.trace 3 a) n2)
      (Nat.le_max_right j (freeWidth a))
    have fn := FreeOperand.grow h (Nat.le_max_left j (freeWidth a))
    exact ⟨[],_,bottom,trivial,wf _,.app (.inst fn (.arr (F1.Boundary.typing_is_proper arg)
      (show F1.HasKind [] bottom .star from .all (.var rfl)))) arg⟩

private theorem free_spine (vs : List Term) (free : FreeHeadLowering.freeHead 0 f = true) :
    FreeHeadLowering.freeHead 0 (Splice.apps f vs) = true := by
  induction vs generalizing f with
  | nil => exact free
  | cons _ _ ih => exact ih (f := .app f _) free

def Redex (m : Term) :=
  ∃ b a vs, m = Splice.apps (.app (.lam b) a) vs

theorem early_redex (h : Early m) : Redex m := by
  obtain ⟨f,a,b,rfl,eq⟩ := h
  rcases CriticalHead.head_cases (.app f a) with ⟨_,abs⟩|⟨i,vs,same⟩|red
  · cases abs
  · have free : FreeHeadLowering.freeHead 0 (.app f a) = true := by
      rw [same]
      exact free_spine _ rfl
    have no := free_step (f := f) free
    rw [eq] at no
    cases no
  · exact red

theorem head (p : Path 3 m w) (nf : redexes w = 0)
    (ok : BelowPass AnyType m) (bad : ¬ F1.Typable m) : Redex m := by
  rcases CriticalHead.head_cases m with ⟨b,rfl⟩|⟨i,vs,rfl⟩|h
  · obtain ⟨B,rfl,q⟩ := peel p
    exact (bad (CriticalHead.lambda_of_body (ok .body q nf))).elim
  · exact (bad (free_case (free_spine vs rfl) p nf ok)).elim
  · exact h

/-- A necessary test on a candidate. The antecedent is independent
of the desired typing of m. In particular the type of every reduct is
tested at the very same endpoint. -/
def Last (P : Term → Term → Prop) (m w : Term) :=
  Path 3 m w ∧ redexes w = 0 ∧ redexes (run 2 m) ≠ 0 ∧
    BelowPass P m ∧ ∀ {n}, Step m n → P n w

theorem two_good (p : Path 3 m w) (nf : redexes w = 0)
    (small : redexes (run 2 m) = 0) : Uniform m w := by
  have q : Path 3 m (run 2 m) := ⟨m,.refl _,Sweep.trace 2 m⟩
  have same := (Sweep.optimal q small).symm.trans (Sweep.optimal p nf)
  rw [← same]
  intro d g wf width good
  exact ThreeUniform.uniform_iff.mp ThreeUniform.two (Sweep.trace 2 m) small wf width good

private theorem descend (enough : ∀ {m w}, Uniform m w → redexes w = 0 → P m w)
    (root : Path 3 m w) (nf : redexes w = 0) (bad : ¬ P m w) :
    ∃ t z, Last P t z ∧ ¬ P t z := by
  have acc := CriticalHead.accessible (SweepStrong.strong root nf)
  induction acc generalizing w with
  | intro m _ ih =>
    by_cases sub : BelowPass P m
    · refine ⟨m,w,⟨root,nf,fun h => bad (enough (two_good root nf h) nf),sub,?_⟩,bad⟩
      intro n s
      exact sub (.step s) (SweepSafe.keep root nf s) nf
    · apply Classical.byContradiction
      intro none
      apply sub
      intro n under u path nu
      exact Classical.byContradiction (fun fail => none (ih n under path nu fail))

/-- Q203 reduces to applications whose outer operator is already a
lambda after at most one complete development. All redexes duplicate
a nonvariable, including those under binders. -/
theorem exact_iff : ThreeUniform.Exact 3 ↔
    ∀ {m w}, Last Uniform m w → Copies m → Early m → Uniform m w := by
  constructor
  · intro h m w last _ _
    exact ThreeUniform.uniform_iff.mp h last.1 last.2.1
  · intro check
    apply ThreeUniform.uniform_iff.mpr
    intro m w path nf
    apply Classical.byContradiction
    intro fail
    obtain ⟨u,v,last,bad⟩ := descend (P := Uniform) (fun h _ => h) path nf fail
    have ⟨p,nv,_,sub,after⟩ := last
    apply bad
    intro d g h sz good
    refine check last ?_ (early p nv sub bad) h sz good
    apply copies_of_loss (fun hit => SweepSafe.positive p nv hit)
    intro b a n hit back
    apply bad
    intro d g wf width good
    exact back wf width (after hit.step wf (Nat.le_trans (scope hit.step) width) good)

theorem hard (p : Path 3 m w) (nf : redexes w = 0) (fail : ¬ F1.Typable m)
    (after : ∀ {n}, Step m n → F1.Typable n) : Hard m := by
  have dup : Copies m := by
    apply copies_of_loss (fun hit => SweepSafe.positive p nf hit)
    intro b a n hit back
    exact fail (ProbeSingleStep.Scoped.typable back (after hit.step))
  apply hard_of_loss dup
  intro b a k n hit back
  exact fail (arbitrary_back back (after hit.hit.step))

/-- Q186 uses no prescribed type. In this case even a normal
application operand must use a variable bound outside the redex. -/
theorem typable_iff : (∀ m, SelfSteps.Three m → F1.Typable m) ↔
    ∀ {m w}, Last AnyType m w → Hard m → Redex m → F1.Typable m := by
  constructor
  · intro h m w last _ _
    exact h m (Sweep.three_iff.mp (Sweep.normal_iff.mpr ⟨_,last.1,last.2.1⟩))
  · intro check m three
    have nf := Sweep.three_iff.mpr three
    apply Classical.byContradiction
    intro fail
    obtain ⟨u,v,last,bad⟩ := descend (P := AnyType) (fun h n => existential h n)
      (Sweep.trace 3 m) nf fail
    have ⟨p,nv,_,sub,after⟩ := last
    exact bad (check last (hard p nv bad after) (head p nv sub bad))

end FrontierResearch.Lowering.ThreeCore
