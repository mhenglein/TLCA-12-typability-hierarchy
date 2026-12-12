import FrontierResearch.Lowering.NestPassivity

/-!
Closure of normal pairs for #192. The two-call test now gives
both a typing and the literal path for all positive depths.
-/
namespace FrontierResearch.Lowering.NestClosure

open Problem5 Problem5.Omega
open Subject SingleRedex FixedOperator NormalHead
open CriticalDemands (context)
open FreeHeadLowering (bottom)
open NestPath (Ends expand body program)
open NestSpec (Pair)
open BatchSpec (Active Returns Limits)
open UniformArrowOperand (calls)
open NestDepth (Neutral Closed AllDepths Finishes Uniform)

private theorem same (dev : Develop a u) (nf : redexes a = 0) (nu : redexes u = 0) :
    u = a := Option.some.inj ((normalDevelopment_complete dev nu).symm.trans
      (normalDevelopment_complete (.refl a) nf))

/-- Non-erasing developments preserve the set of free variables exactly. -/
private theorem support (dev : Develop b a) (i : Nat) :
    0 < occurrences i b ↔ 0 < occurrences i a := by
  induction dev generalizing i with
  | var => rfl
  | lam _ ih => exact ih (i+1)
  | app _ _ l r =>
    simp only [occurrences]
    have left := l i
    have right := r i
    omega
  | @beta b B x X _ _ used l r =>
    simp only [occurrences,RelevantSupport.occurrences_inst]
    have left := l (i+1)
    have right := r i
    have pos : 0 < occurrences i X * occurrences 0 B ↔ 0 < occurrences i X := by
      constructor
      · intro h
        apply Classical.byContradiction
        intro zero
        rw [show occurrences i X = 0 by omega] at h
        simp at h
      · exact fun h => Nat.mul_pos h used
    omega

/-- If a variable is called, the normal lambda substituted for it
must use its parameter or that call cannot develop to normal form. -/
private theorem called (b : Term) (eq : s i = .lam u) (nu : redexes u = 0)
    (hit : calls i b = true) (step : Develop (subst s b) w) (nw : redexes w = 0) :
    0 < occurrences 0 u := by
  induction b generalizing s i u w with
  | var => contradiction
  | lam b ih =>
    cases step with
    | lam sub =>
      have hh : lift s (i+1) = .lam (rename (upRen Nat.succ) u) := by simp [lift,eq,rename]
      have yes := ih hh (by rwa [VariableSpine.redexes_rename]) hit sub nw
      rwa [RelevantSupport.occurrences_upRen] at yes
  | app f a l r =>
    change Develop (.app (subst s f) (subst s a)) w at step
    generalize he : subst s f = F at step
    simp only [calls,Bool.or_eq_true,decide_eq_true_eq] at hit
    cases step with
    | app df da =>
      obtain ⟨ne,nf,na⟩ := NestDepth.app_nf nw
      subst F
      rcases hit with (h | h) | h
      · subst f
        change Develop (s i) _ at df
        rw [eq] at df
        cases df
        exact (ne _ rfl).elim
      · exact l eq nu h df nf
      · exact r eq nu h da na
    | @beta c C _ A dc da used =>
      obtain ⟨kc,ka,_⟩ := RoundPairSupport.good_beta (e := fun _ => bottom)
        ⟨nw,by simp⟩ used
      rcases hit with (h | h) | h
      · subst f
        change s i = .lam c at he
        have e := Term.lam.inj (he.symm.trans eq)
        subst c
        rwa [same dc nu kc.1] at used
      · exact l eq nu h (w := .lam C) (by rw [he]; exact .lam dc) kc.1
      · exact r eq nu h da ka.1

/-- The two occurrences correspond to the same binder y in λx.λy.c.
Neither substitution captures y, even when the arguments are open. -/
private theorem used (pair : Pair (.lam c) v (.lam u))
    (hit : calls 0 (.lam c) = true)
    (step : Develop (inst (.lam c) (.lam u)) (.lam w)) :
    0 < occurrences 0 w := by
  obtain ⟨nu,a,dev,na⟩ := pair.outer
  have live := called (.lam c) (s := one (.lam u)) (i := 0)
    (u := u) rfl nu hit dev na
  have first := pair.inner
  cases first with
  | lam d =>
    cases step with
    | lam e =>
      have x := support d 0
      have y := support e 0
      rw [RelevantSupport.occurrences_lift] at x y
      exact y.mp (x.mpr live)

private abbrev x := Term.var 0
private abbrev I := Term.identity

private theorem selected (nf : redexes (.app f a) = 0)
    (eq : subst (lift (one v)) f = .lam c) : f = .var 1 := by
  cases f with
  | var i =>
    cases i with
    | zero => contradiction
    | succ j => cases j with
      | zero => rfl
      | succ => contradiction
  | lam d => exact ((NestDepth.app_nf nf).1 d rfl).elim
  | app => contradiction

/-- A used binder can give a bare result variable only by returning
its argument unchanged. -/
private theorem bare (pos : 0 < occurrences 0 b) (eq : inst b a = x) : a = x := by
  cases b with
  | lam | app => contradiction
  | var i =>
    cases i with
    | zero => exact eq
    | succ j => simp [occurrences] at pos

/-- If one call results in I, substitution of I in the next call does
the same. At the root only y or an application x a can reach bare y.
In the latter case the argument has also reached bare y. -/
private theorem repeat_id (nf : redexes c = 0)
    (h : Develop (subst (lift (one v)) c) x) :
    Develop (subst (lift (one I)) c) x := by
  induction c with
  | var i =>
    cases i with
    | zero => exact .var _
    | succ j =>
      cases j with
      | zero =>
        change Develop (rename Nat.succ v) x at h
        have no : ¬ 0 < occurrences 0 (rename Nat.succ v) := by
          have eq := RelevantSupport.occurrences_lift (.var 1) (one v)
          change occurrences 0 (rename Nat.succ v) = 0 at eq
          omega
        exact (no ((support h 0).mpr (by decide))).elim
      | succ => cases h
  | lam => cases h
  | app f a _ ih =>
    change Develop (.app (subst (lift (one v)) f) (subst (lift (one v)) a)) x at h
    generalize he : subst (lift (one v)) f = F at h
    have inv {F a} (step : Develop (.app F a) x) :
        (∃ c, F = .lam c) ∧ Develop a x := by
      generalize hx : x = u at step
      cases step with
      | app => contradiction
      | beta _ arg pos =>
        have argx := bare pos hx.symm
        rw [argx] at arg
        rw [← hx]
        exact ⟨⟨_,rfl⟩,arg⟩
    obtain ⟨⟨d,hd⟩,arg⟩ := inv h
    obtain rfl := selected nf (he.trans hd)
    exact .beta (.refl x) (ih (NestDepth.app_nf nf).2.2 arg) (by decide)

theorem identity (nf : redexes (.lam c) = 0)
    (h : Develop (inst (.lam c) v) I) :
    Develop (inst (.lam c) I) I := by
  cases h with
  | lam step => exact .lam (repeat_id nf step)

private theorem id_ready (nf : redexes (.lam c) = 0)
    (h : Develop (inst (.lam c) v) I) : BatchSpec.Ready (.lam c) I :=
  ⟨rfl,I,identity nf h,rfl⟩

-- The body λy.c may gain a second lambda by calling x. Unless x is I,
-- the body of x must already start with that lambda.
private theorem exposes (ni : u ≠ x) (h : inst (rename (upRen Nat.succ) u) a = .lam d) :
    Returns (.lam u) := by
  cases u with
  | lam => trivial
  | app => contradiction
  | var i =>
    cases i with
    | zero => exact (ni rfl).elim
    | succ => contradiction

private theorem returns (nf : redexes (.lam c) = 0) (hit : calls 0 (.lam c) = true)
    (pair : Pair (.lam c) v (.lam u)) (ni : u ≠ x)
    (step : Develop (inst (.lam c) (.lam u)) (.lam w)) (nw : redexes w = 0) :
    Returns (.lam w) → Returns (.lam u) := by
  cases c with
  | var => contradiction
  | lam t =>
    have h := pair.inner
    cases h with
    | lam sub =>
      cases sub
      exact fun _ => trivial
  | app f a =>
    cases step with
    | lam h =>
      change Develop (.app (subst (lift (one (.lam u))) f)
        (subst (lift (one (.lam u))) a)) w at h
      generalize he : subst (lift (one (.lam u))) f = F at h
      cases h with
      | app => intro hw; contradiction
      | @beta b B _ A db da pos =>
        obtain rfl := selected (a := a) nf he
        change Term.lam (rename (upRen Nat.succ) u) = .lam b at he
        obtain rfl := Term.lam.inj he
        have nu : redexes u = 0 := pair.outer.1
        have old : redexes (rename (upRen Nat.succ) u) = 0 := by
          rwa [VariableSpine.redexes_rename]
        have good := RoundPairSupport.good_beta (e := fun _ => bottom) ⟨nw,by simp⟩ pos
        have eq := same db old good.1.1
        rw [eq]
        generalize ew : inst (rename (upRen Nat.succ) u) A = t
        cases t with
        | lam => exact fun _ => exposes ni ew
        | var | app => intro hw; contradiction

/-- Every restriction is triggered by activity or by a second leading
lambda. Losing either property can only remove restrictions. -/
private theorem relax (act : Active w → Active u) (ret : Returns w → Returns u)
    (lim : Limits u i b) : Limits w i b := by
  induction b generalizing i with
  | var => trivial
  | lam _ ih => exact ih lim
  | app _ _ left right =>
    obtain ⟨f,a,one,cond⟩ := lim
    refine ⟨left f,right a,fun h => one (ret h),?_⟩
    intro eq hit
    obtain ⟨ne,nx,last⟩ := cond eq (act hit)
    exact ⟨ne,nx,fun r => last (ret r)⟩

open NestSufficient (sufficient)
/-- A normal pair never gains a call of its own parameter, even at I.
The identity case uses uniqueness of a normal development. -/
theorem activity (nf : redexes (.lam c) = 0) (pair : Pair (.lam c) v (.lam a))
    (dev : Develop (inst (.lam c) (.lam a)) (.lam d)) (nd : redexes d = 0) :
    Active (.lam d) → Active (.lam a) := by
  by_cases e : a = x
  · subst a
    have eq : Term.lam d = I := Option.some.inj
      ((normalDevelopment_complete dev nd).symm.trans
        (normalDevelopment_complete (identity nf pair.inner) rfl))
    rw [eq]
    exact fun h => h
  · exact NestPassivity.previous nf pair e dev nd

/-- In a pair v ↦ u, apply the body to u. Either the result w is I
and stays I, or its use, activity and leading lambdas give exactly the
hypotheses needed for one more normal call. -/
theorem advance (nf : redexes (.lam c) = 0) (hit : calls 0 (.lam c) = true) :
    Closed (.lam c) := by
  intro v u pair
  have hl : ∃ a, u = .lam a := by
    cases pair.inner
    exact ⟨_,rfl⟩
  obtain ⟨a,rfl⟩ := hl
  by_cases id : a = x
  · subst a
    exact ⟨I,rfl,identity nf pair.inner,pair.outer⟩
  obtain ⟨na,z,dev,nz⟩ := pair.outer
  have hz : ∃ d, z = .lam d := by
    cases dev
    exact ⟨_,rfl⟩
  obtain ⟨d,rfl⟩ := hz
  refine ⟨.lam d,na,dev,?_⟩
  by_cases out : d = x
  · subst d
    exact id_ready nf dev
  have ac := activity nf pair dev nz
  have ret := returns nf hit pair id dev nz
  have live := used pair hit dev
  exact sufficient nf nz live out (relax ac ret (BatchShape.limits nf pair.outer))

/-- No further depth test is needed. The first intermediate V does
not change when the requested number of calls changes. -/
theorem all_depths (nf : redexes b = 0) (used : 0 < occurrences 0 b) :
    AllDepths b := by
  apply (NestDepth.criterion nf used).mpr
  rintro c rfl hit
  exact advance nf hit

theorem two_iff_all (nf : redexes b = 0) (used : 0 < occurrences 0 b) :
    Finishes b V 2 ↔ ∀ k, Finishes b V (k+1) :=
  ⟨all_depths nf used V,fun h => h 1⟩

theorem fixed_witness (nf : redexes b = 0) (used : 0 < occurrences 0 b) :
    Ends b 2 m ↔ ∃ V, Develop m V ∧ ∀ k, Finishes b V (k+1) := by
  constructor
  · rintro ⟨V,w,prep,last,nw⟩
    exact ⟨V,prep,all_depths nf used V ⟨w,last,nw⟩⟩
  · rintro ⟨V,prep,all⟩
    obtain ⟨w,last,nw⟩ := all 1
    exact ⟨V,w,prep,last,nw⟩

/-- One closed declaration before the list, original raw syntax,
and a three-round development of every nonempty client. -/
theorem shared (nf : redexes b = 0) (used : 0 < occurrences 0 b) :
    Uniform b (fun _ m => Ends b 2 m) := by
  apply NestDepth.lift_all nf used
  exact fun _ ok => (fixed_witness nf used).mp ok

end FrontierResearch.Lowering.NestClosure
