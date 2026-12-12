import FrontierResearch.Lowering.Nest

/-!
Issue #191. Two families, each with its own fixed declaration.
Within U, r+2 is the number of calls to x. Outside U, each raw input m
has its own positive call count k. Choose one type before any input or list.

One input may call its argument, or start with two lambdas. A chain
x (x t) forbids both properties together. So at depth one every input
can be served by instantiating F and G in ∀A.F A → F (G A).

For a repeated input use the same domain but a more specific choice.
In the direct family F is constant ⊥. In the delayed family it is the
identity. The result preserves the condition to repeat that choice.
The last examples exchange the roles of Δ and λy.λh.h y.
From formal/ run
  lake build FrontierResearch.Lowering.Nest
  lake env lean -t 0 ../reviews/2026-12-12-nest-powers.lean
-/
namespace NestPowers

open FrontierResearch FrontierResearch.Problem5 FrontierResearch.Problem5.Omega
open FrontierResearch.Lowering Subject SingleRedex FixedOperator NormalHead
open CriticalDemands (context)
open FreeHeadLowering (bottom)
open BatchSpec (Active Returns Limits unary mixed flexible)
open NestPath (Ends expand body program)
open NestSpec (chain Pair Iterates)
open SubjectPreservation (typing_weaken_head)

private abbrev x := Term.var 0
private abbrev y := Term.var 1
private abbrev z := Term.var 2
private abbrev A := Ty.var 0

/-- The bodies of λx.x^(r+2) z and λx.λy.λa.x^(r+2) y. -/
def direct (r : Nat) := chain x (r+2) y
def delayed (r : Nat) := Term.lam (.lam (chain z (r+2) y))

private theorem kb : F1.HasKind d bottom .star := .all (.var rfl)
private theorem km : F1.HasKind [unary,unary] mixed .star :=
  .all (.arr (.app (.var rfl) (.var rfl)) (.app (.var rfl) (.app (.var rfl) (.var rfl))))

abbrev scheme (t : Ty) := Ty.all unary (.all unary (.arr mixed t))
abbrev ret (t : Ty) := Ty.all .star (.arr (.app (.var 2) A) t)
abbrev Mono (g : List Ty) (m : Term) := F1.HasType [] g m (.arr bottom bottom)
abbrev Family (g : List Ty) (m : Term) :=
  ∃ a, F1.HasType [] g m (.all .star (.arr A a))

/-- Each use of x maps F S to F (G S). Keep S existential. -/
private theorem direct_op (r : Nat) :
    ∃ t, F1.HasType [] (context 1) (.lam (direct r)) (scheme (.app (.var 1) t)) := by
  let g := [mixed,bottom]
  have fn : F1.HasType [unary,unary] g x mixed := .var rfl km
  have seed : F1.HasType [unary,unary] g y bottom := .var rfl kb
  have go (j : Nat) : ∃ t, F1.HasKind [unary,unary] t .star ∧
      F1.HasType [unary,unary] g (chain x j y) (.app (.var 1) t) := by
    induction j with
    | zero => exact ⟨bottom,kb,.inst seed (.app (.var rfl) kb)⟩
    | succ j ih =>
      obtain ⟨t,kt,h⟩ := ih
      exact ⟨.app (.var 0) t,.app (.var rfl) kt,.app (.inst fn kt) h⟩
  obtain ⟨t,_,h⟩ := go (r+2)
  exact ⟨t,.gen (.gen (.lam km h))⟩

private theorem delayed_op (r : Nat) :
    ∃ t, F1.HasType [] (context 0) (.lam (delayed r)) (scheme (ret t)) := by
  let g := [bottom,Ty.app (.var 2) A,mixed.rename Nat.succ]
  have ky : F1.HasKind [.star,unary,unary] (.app (.var 2) A) .star :=
    .app (.var rfl) (.var rfl)
  have fn : F1.HasType [.star,unary,unary] g z (mixed.rename Nat.succ) :=
    .var rfl (F1.Boundary.kind_rename km (fun {_ _} h => h))
  have go (j : Nat) : ∃ t, F1.HasKind [.star,unary,unary] t .star ∧
      F1.HasType [.star,unary,unary] g (chain z j y) (.app (.var 2) t) := by
    induction j with
    | zero => exact ⟨A,.var rfl,.var rfl ky⟩
    | succ j ih =>
      obtain ⟨t,kt,h⟩ := ih
      exact ⟨.app (.var 1) t,.app (.var rfl) kt,.app (.inst fn kt) h⟩
  obtain ⟨t,_,h⟩ := go (r+2)
  exact ⟨.arr bottom (.app (.var 2) t),.gen (.gen (.lam km (.gen (.lam ky (.lam kb h)))))⟩

private abbrev K := Ty.abs .star bottom
private abbrev J := Ty.abs .star A

/-- Direct case. With F constant ⊥ the result can be used at ⊥ again. -/
private theorem mono_step (fn : F1.HasType [] g f (scheme (.app (.var 1) t)))
    (h : Mono g m) : F1.HasType [] g (.app f m) bottom := by
  have head := F1.HasType.inst (F1.HasType.inst fn
    (show F1.HasKind [] K unary from .abs kb)) (show F1.HasKind [] J unary from .abs (.var rfl))
  have lift := F1Abstraction.type_subst (e := [.star])
    (s := fun i => .var (Nat.succ i)) h (by simp)
  have eq : Ty.subst (fun i => .var (Nat.succ i)) = Ty.rename Nat.succ :=
    funext fun a => ConversionNormal.substVarRename a Nat.succ
  rw [eq] at lift
  have ka : F1.HasKind [.star] A .star := .var rfl
  have kj : F1.HasKind [.star] (.app J A) .star := .app (.abs (.var rfl)) ka
  have cv : F1.Conv [] .star (.all .star (.arr bottom bottom))
      (.all .star (.arr (.app K A) (.app K (.app J A)))) :=
    .all (.arr (.sym (.beta kb ka kb)) (.sym (.beta kb kj kb)))
  have arg := F1.HasType.conv (.gen lift) cv (F1.conv_wellKinded cv).2
  have call := F1.HasType.app head arg
  have take {s} (res : F1.HasType [] g (.app f m) (.app K s)) :
      F1.HasType [] g (.app f m) bottom := by
    cases F1.Boundary.typing_is_proper res with
    | app _ ks => exact .conv res (.beta kb ks kb) kb
  exact take call

/-- Delayed case. At F = identity the domain is the flexible family.
The result is again a family, independently of its tail. -/
private theorem family_step (fn : F1.HasType [] g f (scheme (ret t)))
    (h : Family g m) : Family g (.app f m) := by
  have head := F1.HasType.inst fn (show F1.HasKind [] J unary from .abs (.var rfl))
  have ka : F1.HasKind [.star,unary] A .star := .var rfl
  have kg : F1.HasKind [.star,unary] (.app (.var 1) A) .star := .app (.var rfl) ka
  have cv : F1.Conv [unary] .star
      (.all .star (.arr (.app J A) (.app J (.app (.var 1) A)))) flexible :=
    .all (.arr (.beta (.var rfl) ka ka) (.beta (.var rfl) kg kg))
  have use {q} (hd : F1.HasType [] g f (.all unary
      (.arr (.all .star (.arr (.app J A) (.app J (.app (.var 1) A))))
        (.all .star (.arr (.app J A) q))))) : Family g (.app f m) := by
    cases F1.Boundary.typing_is_proper hd with
    | all kind =>
      cases kind with
      | arr _ kr =>
        have conv := F1.Conv.all (F1.Conv.arr cv (.refl kr))
        have flex := F1.HasType.conv hd conv (F1.conv_wellKinded conv).2
        obtain ⟨_,hm⟩ := h
        obtain ⟨_,res⟩ := BatchInput.call_flexible flex hm
        have finish {s} (hr : F1.HasType [] g (.app f m) (.all .star (.arr (.app J A) s))) :
            Family g (.app f m) := by
          cases F1.Boundary.typing_is_proper hr with
          | all kind =>
            cases kind with
            | arr _ ks =>
              have k : F1.HasKind [.star] A .star := .var rfl
              exact ⟨s,.conv hr (.all (.arr (.beta (.var rfl) k k) (.refl ks)))
                (.all (.arr k ks))⟩
        exact finish res
  exact use head

private theorem normal (i j k : Nat) : redexes (chain (.var i) k (.var j)) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change 0 + 0 + redexes (chain (.var i) k (.var j)) = 0
    simp [ih]

-- A chain x (x t) rejects an active input returning a lambda.
private theorem split (lim : Limits v i (chain (.var i) (r+2) u))
    (ac : Active v) (rv : Returns v) : False :=
  (lim.2.2.2 rfl ac).2.2 rv ⟨_,rfl⟩

private theorem direct_info (r) :
    redexes (direct r) = 0 ∧ Active (.lam (direct r)) ∧ 0 < occurrences 0 (direct r) := by
  have nf : redexes (direct r) = 0 := normal _ _ _
  refine ⟨nf,(BatchVisible.active_test nf).mpr rfl,?_⟩
  simp [direct,chain,occurrences,x]
  omega

private theorem delayed_info (r) :
    redexes (delayed r) = 0 ∧ Active (.lam (delayed r)) ∧ 0 < occurrences 0 (delayed r) := by
  have nf : redexes (delayed r) = 0 := normal 2 1 (r+2)
  refine ⟨nf,(BatchVisible.active_test nf).mpr rfl,?_⟩
  simp [delayed,chain,occurrences,z]
  omega

private theorem apart (j : Nat) : ¬ NestUse.Separate 2 1 (chain z (j+1) y) := by
  induction j with
  | zero => exact fun h => h.2.2 rfl rfl
  | succ j ih => exact fun h => ih h.2.1

/-- The direct inner call must leave a neutral normal result. If the
normal input v began with two lambdas, its outermost call would leave a
lambda. The raw inner application cannot expose that lambda soon enough. -/
private theorem no_return (pair : Pair (direct r) v u) (ne : ∀ d, u ≠ .lam d) :
    ¬ Returns v := by
  intro retv
  obtain ⟨c,rfl⟩ : ∃ c, v = .lam (.lam c) := by
    cases v with
    | app | var => contradiction
    | lam a => cases a with
      | app | var => contradiction
      | lam c => exact ⟨c,rfl⟩
  have h := pair.inner
  have nf := pair.outer.1
  change Develop (.app (.lam (.lam c)) (inst (chain x (r+1) y) (.lam (.lam c)))) u at h
  cases h with
  | @app _ _ _ a l _ =>
    cases l with
    | @lam _ d _ =>
      change 1 + redexes (.lam d) + redexes a = 0 at nf
      omega
  | beta l _ _ =>
    cases l
    exact ne _ rfl

/-- In the delayed family the inner result starts with two lambdas.
The split rules out activity there. A direct use x y survives in the
body, so activity of the first input would make that result active. -/
private theorem passive (pair : Pair (delayed r) v u) : ¬ Active v := by
  have nf := (delayed_info r).1
  have returns : Returns u := by
    have h := pair.inner
    cases h with
    | lam step =>
      cases step
      trivial
  have lim : Limits u 2 (chain z (r+2) y) := BatchShape.limits nf pair.outer
  have quiet : ¬ Active u := fun ac => split lim ac returns
  intro av
  have no := NestUse.separate (c := .lam (chain z (r+2) y)) nf pair quiet av
  exact apart (r+1) no

-- Recover normal images without changing the subject of the typing.
private theorem single (nf : redexes b = 0) (act : Active (.lam b))
    (used : 0 < occurrences 0 b) (ok : Ends b 1 m) (sz : freeWidth m ≤ n) :
    ∃ v, Limits v 0 b ∧ Batch.Offers n m v := by
  obtain ⟨V,w,first,last,nw⟩ := ok
  change Develop (inst b V) w at last
  obtain ⟨v,next,nv,same⟩ := BatchAdvance.recover used last nw
  exact ⟨v,BatchShape.limits nf ⟨nv,w,same,nw⟩,
    BatchFull.supplies nf act first next nv last nw sz⟩

private theorem double (nf : redexes b = 0) (act : Active (.lam b))
    (used : 0 < occurrences 0 b) (ok : Ends b (j+2) m) (sz : freeWidth m ≤ n) :
    ∃ v u, Pair b v u ∧ Batch.Offers n m v ∧ ((∀ c, b ≠ .lam c) → ∀ a, u ≠ .lam a) := by
  obtain ⟨V,w,first,last,nw⟩ := NestPath.ready used (by omega) ok
  obtain ⟨u,inner,nu,outer⟩ := BatchAdvance.recover used last nw
  obtain ⟨v,next,nv,same⟩ := BatchAdvance.recover used inner nu
  refine ⟨v,u,⟨nv,same,nu,w,outer,nw⟩,
    BatchFull.supplies nf act first next nv inner nu sz,?_⟩
  intro ne a eq
  obtain ⟨c,early⟩ := BatchVisible.visible nf act inner nu last nw ⟨a,eq⟩
  cases b with
  | lam => exact ne _ rfl
  | app => contradiction
  | var i =>
    cases i with
    | zero => exact act rfl
    | succ => contradiction

def Shared (b : Term) :=
  ∃ p, ∀ (xs : List (Nat × Term)) (n : Nat),
    (∀ a ∈ xs, 0 < a.1 ∧ Ends b a.1 a.2 ∧ freeWidth a.2 ≤ n+1) →
    F1.HasType [] (context (n+1)) (.lam b) p ∧
      F1.HasType [] (p :: context (n+1)) (body xs) bottom

/-- One set of constraints for the first call. Only the repeated
inputs need the extra invariant required for iteration. -/
private theorem combine (nf : redexes b = 0) (act : Active (.lam b))
    (used : 0 < occurrences 0 b)
    (op : F1.HasType [] (context 1) (.lam b) (scheme t))
    (disjoint : ∀ v, Limits v 0 b → Active v → Returns v → False)
    (repeatCall : ∀ {v u m n}, Pair b v u → Batch.Offers n m v →
      ((∀ c, b ≠ .lam c) → ∀ a, u ≠ .lam a) → Iterates n (scheme t) m) :
    Shared b := by
  refine ⟨scheme t,?_⟩
  intro xs n ok
  have src := FreeOperand.grow op (show 1 ≤ n+1 by omega)
  have fn : F1.HasType [] (scheme t :: context (n+1)) x (scheme t) :=
    .var rfl (F1.Boundary.typing_is_proper src)
  refine ⟨src,?_⟩
  induction xs with
  | nil => exact .var rfl kb
  | cons a xs ih =>
    obtain ⟨k,m⟩ := a
    obtain ⟨pos,pass,sz⟩ := ok (k,m) (by simp)
    have prev := ih (fun a h => ok a (by simp [h]))
    have arg : ∃ s, F1.HasType [] (scheme t :: context (n+1))
        (chain x k (rename Nat.succ m)) s := by
      match k with
      | 0 => exact (Nat.lt_irrefl _ pos).elim
      | 1 =>
        obtain ⟨v,lim,offers⟩ := single nf act used pass sz
        have choices : Mono (context (n+1)) m ∨ Family (context (n+1)) m := by
          by_cases hit : Active v
          · exact .inl (offers.call (disjoint v lim hit))
          · exact .inr (offers.family hit)
        exact BatchInput.from_mixed choices fn
      | j+2 =>
        obtain ⟨v,u,pair,offers,ne⟩ := double nf act used pass sz
        exact repeatCall pair offers ne fn (j+1)
    obtain ⟨_,typed⟩ := arg
    exact .app (.inst prev (.arr (F1.Boundary.typing_is_proper typed) kb)) typed

/-- The first family in #191. One declaration for all depths and lists,
including singleton inputs which cannot be repeated under the test. -/
theorem direct_shared (r : Nat) : Shared (direct r) := by
  obtain ⟨nf,act,used⟩ := direct_info r
  obtain ⟨t,op⟩ := direct_op r
  apply combine nf act used op
  · exact fun _ lim => split (i := 0) (r := r) (u := y) lim
  intro v u m n pair offers ne f fn j
  have neu := ne (by
    intro c eq
    cases eq)
  have start := typing_weaken_head (offers.call (no_return pair neu)) (scheme (.app (.var 1) t))
  refine NestSpec.iterate (Mono _) start ?_ j
  intro a ha
  have res := mono_step fn ha
  exact ⟨.inst res (.arr kb kb),bottom,res⟩

/-- The second family in #191. The input of every repeated call can
offer a whole family, including after an arbitrary number of calls. -/
theorem delayed_shared (r : Nat) : Shared (delayed r) := by
  obtain ⟨nf,act,used⟩ := delayed_info r
  obtain ⟨t,op⟩ := delayed_op r
  apply combine nf act used (FreeOperand.grow op (Nat.zero_le 1))
  · exact fun _ lim => split (i := 2) (r := r) (u := y) lim
  intro v u m n pair offers _ f fn j
  obtain ⟨q,hq⟩ := offers.family (passive pair)
  have start : Family (scheme (ret t) :: context n) (rename Nat.succ m) :=
    ⟨q,typing_weaken_head hq _⟩
  refine NestSpec.iterate (Family _) start ?_ j
  intro a ha
  obtain ⟨s,res⟩ := family_step fn ha
  exact ⟨⟨s,res⟩,_,res⟩

theorem client (shared : Shared b) (used : 0 < occurrences 0 b)
    (xs : List (Nat × Term)) (n : Nat) (ne : xs ≠ [])
    (ok : ∀ a ∈ xs, 0 < a.1 ∧ Ends b a.1 a.2 ∧ freeWidth a.2 ≤ n+1) :
    F1.HasType [] (context (n+1)) (program b xs) bottom ∧
    ∃ a c w, Develop (program b xs) a ∧ Develop a c ∧ Develop c w ∧ redexes w = 0 := by
  obtain ⟨p,all⟩ := shared
  obtain ⟨src,h⟩ := all xs n ok
  exact ⟨.app (.lam (F1.Boundary.typing_is_proper src) h) src,
    NestPath.three used ne (fun a ha => ⟨(ok a ha).1,(ok a ha).2.1⟩)⟩

private abbrev L := Term.lam (.lam (.app x y))
private abbrev D := Term.selfApp
private abbrev samples := [(1,L),(2,D)]
private abbrev swapped := [(1,D),(2,L)]

private theorem accepts (ok : (normalDevelopment (expand b k m)).isSome = true) :
    Ends b k m := by
  cases e : normalDevelopment (expand b k m) with
  | none => simp [e] at ok
  | some w => exact ⟨m,w,.refl m,normalDevelopment_iff.mp e⟩

example : body samples = .app (.app y (.app x (.app x D))) (.app x L) := rfl
example : body swapped = .app (.app y (.app x (.app x L))) (.app x D) := rfl

-- Convenient finite controls use the same terms in opposite roles.
theorem first :
    F1.HasType [] (context 1) (program (direct 0) samples) bottom ∧
    ∃ a c w, Develop (program (direct 0) samples) a ∧ Develop a c ∧
      Develop c w ∧ redexes w = 0 := by
  apply client (direct_shared 0) (direct_info 0).2.2 _ 0 (by decide)
  intro a h
  simp only [samples,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl <;> exact ⟨by decide,accepts (by decide),by decide⟩

theorem second :
    F1.HasType [] (context 1) (program (delayed 0) swapped) bottom ∧
    ∃ a c w, Develop (program (delayed 0) swapped) a ∧ Develop a c ∧
      Develop c w ∧ redexes w = 0 := by
  apply client (delayed_shared 0) (delayed_info 0).2.2 _ 0 (by decide)
  intro a h
  simp only [swapped,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl <;> exact ⟨by decide,accepts (by decide),by decide⟩

private theorem rejects (bad : normalDevelopment (expand b 2 m) = none)
    (fixed : ∀ v, Develop m v → v = m) : ¬ Ends b 2 m := by
  rintro ⟨v,w,step,last,nw⟩
  obtain rfl := fixed v step
  rw [normalDevelopment_iff.mpr ⟨last,nw⟩] at bad
  contradiction

theorem no_second_L : ¬ Ends (direct 0) 2 L := by
  apply rejects (by decide)
  intro v h
  cases h with
  | lam h =>
    cases h with
    | lam h =>
      cases h with
      | app l r => cases l; cases r; rfl

theorem no_second_D : ¬ Ends (delayed 0) 2 D := by
  apply rejects (by decide)
  intro v h
  cases h with
  | lam h =>
    cases h with
    | app l r => cases l; cases r; rfl

#print axioms direct_shared
#print axioms delayed_shared
#print axioms client
#print axioms first
#print axioms second
#print axioms no_second_L
#print axioms no_second_D

end NestPowers
