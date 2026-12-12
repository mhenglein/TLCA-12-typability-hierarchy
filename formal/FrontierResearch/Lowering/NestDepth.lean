import FrontierResearch.Lowering.Nest

/-!
One final development at a fixed preliminary input. The neutral case
propagates directly. For a body starting with a lambda, criterion reduces
the all-depth question to closure of normal pairs. NestClosure proves
the remaining implication.
-/
namespace FrontierResearch.Lowering.NestDepth
open Problem5 Problem5.Omega
open Subject SingleRedex FixedOperator NormalHead
open CriticalDemands (context)
open FreeHeadLowering (bottom)
open NestPath (Ends expand body program)
open UniformArrowOperand (calls)

def Neutral (t : Term) := ∀ c, t ≠ .lam c

private theorem renamed (h : Neutral t) : Neutral (rename Nat.succ t) := by
  cases t with
  | lam c => exact (h c rfl).elim
  | var | app => intro c eq; contradiction

theorem app_nf (nf : redexes (.app f a) = 0) :
    Neutral f ∧ redexes f = 0 ∧ redexes a = 0 := by
  unfold redexes at nf
  refine ⟨?_,by omega,by omega⟩
  rintro c rfl
  change 1 + redexes (.lam c) + redexes a = 0 at nf
  omega

theorem make_app (ne : Neutral f) (fn : redexes f = 0) (arg : redexes a = 0) :
    redexes (.app f a) = 0 := by
  unfold redexes
  rw [fn,arg]
  cases f with
  | lam c => exact (ne c rfl).elim
  | var | app => rfl

/-- Developing every substituted term in parallel preserves normality
of the surrounding body when variables in function position receive
neutral results. The intermediate substitutions may contain redexes. -/
private theorem through (nf : redexes b = 0) (maps : ∀ i, Develop (s i) (t i))
    (norm : ∀ i, redexes (t i) = 0) (safe : ∀ i, calls i b = true → Neutral (t i)) :
    Develop (subst s b) (subst t b) ∧ redexes (subst t b) = 0 := by
  induction b generalizing s t with
  | var i => exact ⟨maps i,norm i⟩
  | lam b ih =>
    have lifted : ∀ i, Develop (lift s i) (lift t i) := by
      rintro (_|i)
      · exact .var _
      · exact RoundPairTyping.dev_rename (maps i) _
    have ok : ∀ i, redexes (lift t i) = 0 := by
      rintro (_|i)
      · rfl
      · simp [lift,VariableSpine.redexes_rename,norm]
    have avoid : ∀ i, calls i b = true → Neutral (lift t i) := by
      rintro (_|i) hit
      · intro c eq; contradiction
      · exact renamed (safe i hit)
    obtain ⟨step,doneB⟩ := ih nf lifted ok avoid
    exact ⟨.lam step,doneB⟩
  | app f a l r =>
    obtain ⟨ne,nfF,nfA⟩ := app_nf nf
    obtain ⟨df,uf⟩ := l nfF maps norm (fun i h => safe i (by simp [calls,h]))
    obtain ⟨da,ua⟩ := r nfA maps norm (fun i h => safe i (by simp [calls,h]))
    refine ⟨.app df da,make_app ?_ uf ua⟩
    cases f with
    | var i => exact safe i (by simp [calls])
    | lam c => exact (ne c rfl).elim
    | app => intro c eq; contradiction

theorem extend (nf : redexes b = 0) (dev : Develop v w) (nw : redexes w = 0)
    (safe : calls 0 b = true → Neutral w) :
    Develop (inst b v) (inst b w) ∧ redexes (inst b w) = 0 := by
  apply through (s := one v) (t := one w) nf
  · rintro (_|i)
    · exact dev
    · exact .var _
  · rintro (_|i)
    · exact nw
    · rfl
  · rintro (_|i) hit
    · exact safe hit
    · intro c eq; contradiction

/-- A neutral result keeps its shape when it is passed to any normal
body other than a lambda. -/
private theorem stays (bne : Neutral b) (ne : Neutral w) : Neutral (inst b w) := by
  cases b with
  | var i =>
    cases i with
    | zero => exact ne
    | succ => intro c eq; contradiction
  | lam c => exact (bne c rfl).elim
  | app => intro c eq; contradiction

/-- One neutral result suffices. The k-fold expansion of this result is
already normal and gives the next endpoint without another round. -/
theorem propagate (nf : redexes b = 0) (bne : Neutral b) (step : Develop (inst b V) w)
    (nw : redexes w = 0) (ne : Neutral w) (j : Nat) :
    Develop (expand b (j+1) V) (expand b j w) ∧ redexes (expand b j w) = 0 ∧
      Neutral (expand b j w) := by
  induction j with
  | zero => exact ⟨step,nw,ne⟩
  | succ j ih =>
    obtain ⟨d,h⟩ := extend nf ih.1 ih.2.1 (fun _ => ih.2.2)
    exact ⟨d,h,stays bne ih.2.2⟩

/-- Even a lambda body works when the substituted parameter is never called. -/
theorem uncalled (nf : redexes b = 0) (quiet : calls 0 b = false)
    (step : Develop (inst b V) w) (nw : redexes w = 0) (j : Nat) :
    Develop (expand b (j+1) V) (expand b j w) ∧ redexes (expand b j w) = 0 := by
  induction j with
  | zero => exact ⟨step,nw⟩
  | succ j ih => exact extend nf ih.1 ih.2 (by simp [quiet])

def Finishes (b V : Term) (k : Nat) :=
  ∃ w, Develop (expand b k V) w ∧ redexes w = 0

/-- The first result may be a lambda only if x is never called. -/
def Good (b V : Term) :=
  ∃ w, Develop (inst b V) w ∧ redexes w = 0 ∧ (calls 0 b = true → Neutral w)

/-- The only case set aside is λx.λy.c with x called in c. -/
def Scope (b : Term) := calls 0 b = false ∨ Neutral b

theorem good_all (nf : redexes b = 0) (scope : Scope b) (ok : Good b V) (j : Nat) :
    Finishes b V (j+1) := by
  obtain ⟨w,step,nw,safe⟩ := ok
  refine ⟨expand b j w,?_⟩
  cases h : calls 0 b with
  | false => exact uncalled nf h step nw j
  | true =>
    have bne := scope.resolve_left (by simp [h])
    obtain ⟨dev,n,_⟩ := propagate nf bne step nw (safe h) j
    exact ⟨dev,n⟩

/-- Recover one normal result from the double expansion. Visibility
rules out a lambda at that result if x is called. It would already
have to be visible in the *unreduced* inst b V. -/
theorem two_good (nf : redexes b = 0) (used : 0 < occurrences 0 b) (scope : Scope b)
    (ok : Finishes b V 2) : Good b V := by
  obtain ⟨w,step,nw⟩ := ok
  change Develop (inst b (inst b V)) w at step
  obtain ⟨u,inner,nu,_⟩ := BatchAdvance.recover used step nw
  refine ⟨u,inner,nu,?_⟩
  intro hit c eq
  have bne := scope.resolve_left (by simp [hit])
  obtain ⟨d,e⟩ := BatchVisible.visible nf ((BatchVisible.active_test nf).mpr hit)
    inner nu step nw ⟨c,eq⟩
  cases b with
  | lam a => exact bne a rfl
  | var i => cases i <;> contradiction
  | app => contradiction

/-- At every positive depth use the very same V as at depth two. -/
theorem two_iff_all (nf : redexes b = 0) (used : 0 < occurrences 0 b) (scope : Scope b) :
    Finishes b V 2 ↔ ∀ j, Finishes b V (j+1) :=
  ⟨fun ok => good_all nf scope (two_good nf used scope ok),fun all => all 1⟩

theorem two_iff_good (nf : redexes b = 0) (used : 0 < occurrences 0 b) (scope : Scope b) :
    Finishes b V 2 ↔ Good b V :=
  ⟨two_good nf used scope,fun ok => good_all nf scope ok 1⟩

/-- The root of a normal application f a stays an application in one
development after substituting for x if f is not literally x. This
includes (x u) a, since the new root redex cannot contract in that round. -/
private theorem root (nf : redexes (.app f a) = 0) (ne : f ≠ .var 0)
    (step : Develop (inst (.app f a) V) w) : Neutral w := by
  have left : Neutral (inst f V) := by
    cases f with
    | lam c => exact ((app_nf nf).1 c rfl).elim
    | app => intro c h; contradiction
    | var i =>
      cases i with
      | zero => exact (ne rfl).elim
      | succ => intro c h; contradiction
  change Develop (.app (inst f V) (inst a V)) w at step
  generalize e : inst f V = t at step
  cases step with
  | app => intro c h; contradiction
  | beta => exact (left _ e).elim

def Simple (b : Term) :=
  calls 0 b = false ∨ ∃ f a, b = .app f a ∧ f ≠ .var 0

theorem one_all (nf : redexes b = 0) (simple : Simple b)
    (ok : Finishes b V 1) (j : Nat) : Finishes b V (j+1) := by
  obtain ⟨w,step,nw⟩ := ok
  rcases simple with quiet|⟨f,a,rfl,ne⟩
  · exact ⟨_,uncalled nf quiet step nw j⟩
  · exact good_all nf (.inr (by intro c eq; contradiction))
      ⟨w,step,nw,fun _ => root nf ne step⟩ j

theorem ends_all (nf : redexes b = 0) (used : 0 < occurrences 0 b) (scope : Scope b)
    (ok : Ends b 2 m) :
    ∃ V, Develop m V ∧ ∀ j, Finishes b V (j+1) := by
  obtain ⟨V,w,first,last,nw⟩ := ok
  exact ⟨V,first,(two_iff_all nf used scope).mp ⟨w,last,nw⟩⟩

/-- The same p must work for every input list at every width.
No reduction path is asked of an empty list, since d would be unused. -/
def Uniform (b : Term) (test : Nat → Term → Prop) :=
  ∃ p, ∀ (xs : List (Nat × Term)) (n : Nat), freeWidth (.lam b) ≤ n+1 →
    (∀ a ∈ xs, 0 < a.1 ∧ test a.1 a.2 ∧ freeWidth a.2 ≤ n+1) →
    F1.HasType [] (context (n+1)) (.lam b) p ∧
    F1.HasType [] (p :: context (n+1)) (body xs) bottom ∧
    F1.HasType [] (context (n+1)) (program b xs) bottom ∧
    (xs ≠ [] → ∃ a c w, Develop (program b xs) a ∧ Develop a c ∧
      Develop c w ∧ redexes w = 0)

theorem lift_all (nf : redexes b = 0) (used : 0 < occurrences 0 b)
    (lift : ∀ {k m}, 0 < k → test k m → ∃ V, Develop m V ∧ ∀ j, Finishes b V (j+1)) :
    Uniform b test := by
  obtain ⟨p,shared⟩ := Nest.shared nf used
  refine ⟨p,?_⟩
  intro xs n sz ok
  have every : ∀ a ∈ xs, ∀ j, Ends b (j+1) a.2 := by
    intro a ha j
    obtain ⟨V,step,all⟩ := lift (ok a ha).1 (ok a ha).2.1
    obtain ⟨w,dev,nw⟩ := all j
    exact ⟨V,w,step,dev,nw⟩
  obtain ⟨src,use⟩ := shared xs n sz
    (fun a ha => ⟨(ok a ha).1,NestPath.two.mp (every a ha 1),(ok a ha).2.2⟩)
  refine ⟨src,use,.app (.lam (F1.Boundary.typing_is_proper src) use) src,?_⟩
  intro ne
  apply NestPath.three used ne
  intro a ha
  have pos := (ok a ha).1
  refine ⟨pos,?_⟩
  cases h : a.1 with
  | zero => omega
  | succ j => exact every a ha j

theorem two_client (nf : redexes b = 0) (used : 0 < occurrences 0 b) (scope : Scope b) :
    Uniform b (fun _ m => Ends b 2 m) :=
  lift_all nf used (fun _ ok => ends_all nf used scope ok)

theorem one_client (nf : redexes b = 0) (used : 0 < occurrences 0 b) (simple : Simple b) :
    Uniform b (fun _ m => Ends b 1 m) := by
  apply lift_all nf used
  rintro k m _ ⟨V,w,first,last,nw⟩
  exact ⟨V,first,one_all nf simple ⟨w,last,nw⟩⟩

/-- #191 in full for every simple body. One closed declaration,
each raw input at exactly its own test, with a path for nonempty lists. -/
theorem own_tests (nf : redexes b = 0) (used : 0 < occurrences 0 b) (simple : Simple b) :
    Uniform b (Ends b) := by
  obtain ⟨p,h⟩ := one_client nf used simple
  refine ⟨p,?_⟩
  intro xs n sz ok
  apply h xs n sz
  intro a ha
  obtain ⟨pos,endk,width⟩ := ok a ha
  refine ⟨pos,?_,width⟩
  by_cases le : 2 ≤ a.1
  · exact NestPath.shorter used (NestPath.two.mpr (NestPath.ready used le endk))
  · rwa [show a.1 = 1 by omega] at endk

section Lambda

-- Reverse the early-development operation when it did not reveal a
-- previously hidden lambda. A normal substitution value has no choice of step.
theorem still (nf : redexes t = 0) (h : Develop t u) : u = t := by
  induction h with
  | var => rfl
  | lam _ ih => rw [ih nf]
  | app _ _ l r => rw [l (app_nf nf).2.1,r (app_nf nf).2.2]
  | beta => exact ((app_nf nf).1 _ rfl).elim

private def Visible (s t : Nat → Term) :=
  ∀ i, Neutral (s i) → Neutral (t i)

private theorem lift_visible (vis : Visible s t) : Visible (lift s) (lift t) := by
  rintro (_|i) ne
  · intro c eq; contradiction
  · apply renamed
    apply vis i
    intro c h
    apply ne (rename (upRen Nat.succ) c)
    simp [lift,h,rename]

private theorem also_lambda (vis : Visible s t) (e : subst t f = .lam b) :
    ∃ a, subst s f = .lam a := by
  cases f with
  | var i =>
    apply Classical.byContradiction
    intro absent
    exact vis i (fun c h => absent ⟨_,h⟩) b e
  | lam a => exact ⟨_,rfl⟩
  | app => contradiction

/-- If each substitute already exposed every lambda present at the
head of its normal image, a parallel step on the images can be replayed
on the original substitutes. This is a lemma about developments. -/
private theorem replay (b : Term) (maps : ∀ i, Develop (s i) (t i))
    (norm : ∀ i, redexes (t i) = 0) (vis : Visible s t)
    (dev : Develop (subst t b) w) : Develop (subst s b) w := by
  induction b generalizing s t w with
  | var i =>
    rw [still (norm i) dev]
    exact maps i
  | lam b ih =>
    change Develop (.lam (subst (lift t) b)) w at dev
    cases dev with
    | lam step =>
      apply Develop.lam
      apply ih (s := lift s) (t := lift t) _ _ (lift_visible vis) step
      · rintro (_|i)
        · exact .var _
        · exact RoundPairTyping.dev_rename (maps i) _
      · rintro (_|i)
        · rfl
        · simp [lift,VariableSpine.redexes_rename,norm]
  | app f a l r =>
    change Develop (.app (subst t f) (subst t a)) w at dev
    generalize eq : subst t f = F at dev
    cases dev with
    | app df da =>
      subst F
      exact .app (l maps norm vis df) (r maps norm vis da)
    | @beta c C _ A dc da used =>
      have fn := l maps norm vis (w := .lam C) (by rw [eq]; exact .lam dc)
      obtain ⟨d,hd⟩ := also_lambda vis eq
      change Develop (.app (subst s f) (subst s a)) _
      rw [hd] at fn ⊢
      cases fn with
      | lam step => exact .beta step (r maps norm vis da) used

theorem replay_visible (vis : Neutral v → Neutral u) (step : Develop v u)
    (nu : redexes u = 0) (outer : Develop (inst b u) w) :
    Develop (inst b v) w := by
  apply replay b (s := one v) (t := one u) _ _ _ outer
  · rintro (_|i)
    · exact step
    · exact .var _
  · rintro (_|i)
    · exact nu
    · rfl
  · rintro (_|i) ne
    · exact vis ne
    · intro c eq; contradiction

private theorem back (src : ∃ d, v = .lam d) (step : Develop v u)
    (nu : redexes u = 0) (outer : Develop (inst b u) w) :
    Develop (inst b v) w := by
  obtain ⟨d,rfl⟩ := src
  exact replay_visible (fun ne => (ne d rfl).elim) step nu outer

open NestSpec (Pair)

/-- #192 with V held fixed. -/
def AllDepths (b : Term) :=
  ∀ V, Finishes b V 2 → ∀ j, Finishes b V (j+1)

def Next (b : Term) := ∀ V, Finishes b V 2 → Finishes b V 3

/-- If v and its normal result u can each be used once, can the normal
result of calling on u be used once more? All three inputs are normal.
There are no raw first rounds or arbitrarily long chains in this question. -/
def Closed (b : Term) :=
  ∀ v u, Pair b v u → ∃ w, Pair b u w

private theorem shift (k : Nat) : expand b k (inst b V) = expand b (k+1) V := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change inst b (expand b k (inst b V)) = inst b (expand b (k+1) V)
    rw [ih]

theorem next_iff (used : 0 < occurrences 0 b) : AllDepths b ↔ Next b := by
  refine ⟨fun h V two => h V two 2,?_⟩
  intro advance V two j
  induction j generalizing V with
  | zero =>
    obtain ⟨w,last,nw⟩ := two
    obtain ⟨u,dev,nu,_⟩ := BatchAdvance.recover (v := inst b V) used last nw
    exact ⟨u,dev,nu⟩
  | succ j ih =>
    have go := ih (inst b V) (advance V two)
    unfold Finishes at go
    rw [shift] at go
    exact go

private theorem head (j : Nat) : ∃ d, expand (.lam c) (j+1) V = .lam d :=
  ⟨_,rfl⟩

/-- Every pair really can be used in the double test for a lambda body.
One must replay through an already visible lambda for this implication. -/
theorem realize (pair : Pair (.lam c) v u) : Finishes (.lam c) v 2 := by
  obtain ⟨nu,w,last,nw⟩ := pair.outer
  exact ⟨w,back (b := .lam c) (head (c := c) (V := v) 0) pair.inner nu last,nw⟩

/-- Exact reduction of the remaining case to closure of normal pairs.
NestClosure.advance supplies the remaining closure proof. -/
theorem lambda_iff (used : 0 < occurrences 0 (.lam c)) :
    AllDepths (.lam c) ↔ Closed (.lam c) := by
  rw [next_iff used]
  constructor
  · intro go v u pair
    obtain ⟨a,last,na⟩ := go v (realize pair)
    obtain ⟨w,middle,nw,outer⟩ :=
      BatchAdvance.recover (v := expand (.lam c) 2 v) used last na
    have step := BatchAdvance.transfer (b := .lam c) pair.inner pair.outer.1 middle nw
    exact ⟨w,pair.outer.1,step,nw,a,outer,na⟩
  · intro push V two
    obtain ⟨a,last,na⟩ := two
    obtain ⟨u,inner,nu,outer⟩ :=
      BatchAdvance.recover (v := inst (.lam c) V) used last na
    obtain ⟨v,_,nv,first⟩ := BatchAdvance.recover (v := V) used inner nu
    obtain ⟨w,pair⟩ := push v u ⟨nv,first,nu,a,outer,na⟩
    obtain ⟨nw,z,step,nz⟩ := pair.outer
    have two' := back (b := .lam c) (head (c := c) (V := V) 0) inner nu pair.inner
    exact ⟨z,back (b := .lam c) (head (c := c) (V := V) 1) two' nw step,nz⟩

/-- The full question for a fixed normal, used body is reduced to the
local implication on normal pairs, only when that body starts with λ
and calls x. This gives the precise obligation left by this note. -/
theorem criterion (nf : redexes b = 0) (used : 0 < occurrences 0 b) :
    AllDepths b ↔ (∀ c, b = .lam c → calls 0 b = true → Closed (.lam c)) := by
  constructor
  · rintro all c rfl _
    exact (lambda_iff used).mp all
  · intro solve
    by_cases scope : Scope b
    · exact fun _ => (two_iff_all nf used scope).mp
    have hit : calls 0 b = true := by
      cases h : calls 0 b with
      | true => rfl
      | false => exact (scope (.inl h)).elim
    have starts : ∃ c, b = .lam c := by
      apply Classical.byContradiction
      intro absent
      exact scope (.inr fun c h => absent ⟨c,h⟩)
    obtain ⟨c,rfl⟩ := starts
    exact (lambda_iff used).mpr (solve c rfl hit)

end Lambda

end FrontierResearch.Lowering.NestDepth
