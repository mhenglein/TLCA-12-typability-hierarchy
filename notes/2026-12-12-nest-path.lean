import FrontierResearch.Lowering.Nest

/-!
#192 and #191, local proof. Work with the literal non-erasing development
relation. The preliminary m ⇒ V, when present, is fixed across all depths.

* two_iff_all gives #192 when b does not start with a lambda or does not call x.
* own_tests gives #191 if b does not call x or has the form f a with f ≠ x.
* criterion reduces the remaining #192 obligation to closure on normal pairs
  for b = λy.c that calls x. That closure stays open.
From formal/ run
  lake build FrontierResearch.Lowering.Nest
  lake env lean -t 0 ../notes/2026-12-12-nest-path.lean
-/
namespace NestDepth
open FrontierResearch FrontierResearch.Problem5 FrontierResearch.Problem5.Omega
open FrontierResearch.Lowering Subject SingleRedex FixedOperator NormalHead
open CriticalDemands (context)
open FreeHeadLowering (bottom)
open NestPath (Ends expand body program)
open UniformArrowOperand (calls)

def Neutral (t : Term) := ∀ c, t ≠ .lam c

private theorem renamed (h : Neutral t) : Neutral (rename Nat.succ t) := by
  cases t with
  | lam c => exact (h c rfl).elim
  | var | app => intro c eq; contradiction

private theorem app_nf (nf : redexes (.app f a) = 0) :
    Neutral f ∧ redexes f = 0 ∧ redexes a = 0 := by
  unfold redexes at nf
  refine ⟨?_,by omega,by omega⟩
  rintro c rfl
  change 1 + redexes (.lam c) + redexes a = 0 at nf
  omega

private theorem make_app (ne : Neutral f) (fn : redexes f = 0) (arg : redexes a = 0) :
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

private theorem lift_all (nf : redexes b = 0) (used : 0 < occurrences 0 b)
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

private abbrev x := Term.var 0
private abbrev y := Term.var 1
private abbrev I := Term.identity
private abbrev D := Term.selfApp
private abbrev L := Term.lam (.lam (.app x y))
private abbrev twice := Term.app x (.app x y)
private abbrev twoArgs := Term.app (.app x y) y
private abbrev pack := Term.lam (.app x y)
private abbrev raw := Term.app I D

private theorem tested (h : (normalDevelopment (expand b j m)).isSome = true) :
    Finishes b m j := by
  cases e : normalDevelopment (expand b j m) with
  | none => simp [e] at h
  | some w => exact ⟨w,normalDevelopment_iff.mp e⟩

-- A literal one-call exception. The root really is a direct use of x,
-- and substituting L for x exposes a lambda only after the round.
example : Finishes twice L 1 := tested (by decide)
example : ¬ Finishes twice L 2 := by
  rintro ⟨w,h,nf⟩
  have bad : normalDevelopment (expand twice 2 L) = none := by decide
  rw [normalDevelopment_iff.mpr ⟨h,nf⟩] at bad
  contradiction

theorem all_double (j : Nat) : Finishes twice D (j+1) :=
  (two_iff_all (b := twice) (by decide) (by decide)
    (.inr (by intro c eq; contradiction))).mp (tested (by decide)) j

-- The lambda body λy.y x passes x as data. There is no restriction
-- on the shape of the normal endpoint of its first call.
theorem all_pack (j : Nat) : Finishes pack L (j+1) :=
  one_all (by decide) (.inl rfl) (tested (by decide)) j

-- The receiver z is also the free variable of U = λx.(x z) z.
-- Closing over z gives a closed term, even with the raw input I Δ.
private abbrev client (j : Nat) := [(1,I),(j+1,raw)]
private theorem tick : Develop raw D := .beta (.refl x) (.refl D) (by decide)

theorem closed (j : Nat) :
    F1.HasType [] [] (.lam (program twoArgs (client j))) (.arr bottom bottom) ∧
    (∃ a c w, Develop (program twoArgs (client j)) a ∧ Develop a c ∧
      Develop c w ∧ redexes w = 0) := by
  have simple : Simple twoArgs := .inr ⟨_,_,rfl,by simp [x]⟩
  obtain ⟨p,h⟩ := one_client (by decide) (by decide) simple
  obtain ⟨_,_,typed,path⟩ := h (client j) 0 (by decide) (by
    intro a ha
    simp only [client,List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl|rfl
    · obtain ⟨w,step,nw⟩ := tested (b := twoArgs) (j := 1) (m := I) (by decide)
      exact ⟨by decide,⟨I,w,.refl I,step,nw⟩,by decide⟩
    · obtain ⟨w,step,nw⟩ := tested (b := twoArgs) (j := 1) (m := D) (by decide)
      exact ⟨Nat.succ_pos _,⟨D,w,tick,step,nw⟩,by change freeWidth raw ≤ 1; decide⟩)
  exact ⟨.lam (.all (.var rfl)) typed,path (by simp [client])⟩

example (j : Nat) : freeWidth (.lam (program twoArgs (client j))) = 0 := by
  have arg (k : Nat) : freeWidth (NestSpec.chain x k (rename Nat.succ raw)) ≤ 1 := by
    induction k with
    | zero => decide
    | succ k ih => exact Nat.max_le.mpr ⟨Nat.le_refl _,ih⟩
  have part := arg (j+1)
  simp only [program,body,freeWidth,
    show freeWidth (NestSpec.chain (.var 0) 1 (rename Nat.succ I)) = 1 by decide]
  unfold x at part
  omega

section Lambda

-- Reverse the early-development operation when it did not reveal a
-- previously hidden lambda. A normal substitution value has no choice of step.
private theorem still (nf : redexes t = 0) (h : Develop t u) : u = t := by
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
on the original substitutes. This is about developments, not typings. -/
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

private theorem back (src : ∃ d, v = .lam d) (step : Develop v u)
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
    · obtain ⟨d,rfl⟩ := src
      exact (ne d rfl).elim
    · intro c eq; contradiction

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
This theorem does not assume or establish that closure. -/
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

-- λx.λy.x (x y) lies in the outstanding class. This instance has two
-- consecutive normal pairs. It checks both uses of the replay lemma.
private abbrev iter := Term.lam (.app y (.app y x))
private abbrev dup (a : Term) := Term.app a a
private abbrev spread := Term.lam (dup (dup x))
private abbrev again := Term.lam (dup (dup (dup (dup x))))

theorem inhabited : Pair iter D spread ∧ (∃ w, Pair iter spread w) ∧ Finishes iter D 3 := by
  have first : Develop (inst iter D) spread :=
    (normalDevelopment_iff.mp (show normalDevelopment (inst iter D) = some spread by decide)).1
  obtain ⟨middle,nw⟩ := normalDevelopment_iff.mp
    (show normalDevelopment (inst iter spread) = some again by decide)
  obtain ⟨z,last,nz⟩ := tested (b := iter) (m := again) (j := 1) (by decide)
  have nw1 : redexes spread = 0 := by decide
  have left : Pair iter D spread := ⟨by decide,first,nw1,again,middle,nw⟩
  have right : Pair iter spread again := ⟨nw1,middle,nw,z,last,nz⟩
  have two := back (b := iter) (v := inst iter D) ⟨_,rfl⟩ first nw1 middle
  exact ⟨left,⟨again,right⟩,z,back (b := iter) (v := expand iter 2 D) ⟨_,rfl⟩ two nw last,nz⟩

-- If the lambda returned by the first call discards its parameter,
-- the second call cannot contract it in the non-erasing relation.
private abbrev ignores := Term.lam (.app y (.var 2))
example : Finishes ignores I 1 := tested (by decide)
example : ¬ Finishes ignores I 2 := by
  rintro ⟨w,step,nw⟩
  have bad : normalDevelopment (expand ignores 2 I) = none := by decide
  rw [normalDevelopment_iff.mpr ⟨step,nw⟩] at bad
  contradiction

end Lambda

#print axioms propagate
#print axioms two_iff_good
#print axioms two_iff_all
#print axioms one_all
#print axioms two_client
#print axioms one_client
#print axioms own_tests
#print axioms all_double
#print axioms all_pack
#print axioms closed
#print axioms next_iff
#print axioms realize
#print axioms lambda_iff
#print axioms criterion
#print axioms inhabited
end NestDepth
