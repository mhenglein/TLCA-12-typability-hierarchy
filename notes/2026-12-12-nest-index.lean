import FrontierResearch.Lowering.Nest

/-!
A diagnostic for #191.  From formal/ run
  lake build FrontierResearch.Lowering.Nest
  lake env lean -t 0 ../notes/2026-12-12-nest-index.lean

Use U = λx.x (λy.y ((x z) z)), I = λt.t, E = λt.z t.
I passes the single test only.  E passes the double test.
For this U, every raw input passing even the one-call test works at
any positive depth, with one shared type p. The path theorem uses
each input's actual test. Other operators remain open. No Fω premise.
-/
namespace NestIndex

open FrontierResearch FrontierResearch.Problem5 FrontierResearch.Problem5.Omega
open FrontierResearch.Lowering Subject SingleRedex FixedOperator NormalHead
open CriticalDemands (context)
open FreeHeadLowering (bottom)
open NestPath (expand Ends body program)
open NestSpec (chain)

private abbrev x := Term.var 0
private abbrev y := Term.var 1
private abbrev z := Term.var 2
private abbrev I := Term.identity
private abbrev E := Term.lam (.app y x)
private abbrev b := Term.app x (.lam (.app x (.app (.app y z) z)))
private abbrev inputs := [(1,I),(2,E)]

example : redexes (.lam b) = 0 ∧ 0 < occurrences 0 b := by decide
example : (normalDevelopment (expand b 1 I)).isSome = true := by decide
example : normalDevelopment (expand b 2 I) = none := by decide
example : (normalDevelopment (expand b 2 E)).isSome = true := by decide

-- Every development of I is I, so a different first round cannot repair the failure.
theorem fails : ¬ Ends b 2 I := by
  rintro ⟨v,w,step,last,nf⟩
  cases step with
  | lam sub =>
    cases sub
    have bad : normalDevelopment (expand b 2 I) = none := by decide
    change Develop (expand b 2 I) w at last
    rw [normalDevelopment_iff.mpr ⟨last,nf⟩] at bad
    contradiction

private theorem tested (h : (normalDevelopment (expand b k m)).isSome = true) :
    Ends b k m := by
  cases e : normalDevelopment (expand b k m) with
  | none => simp [e] at h
  | some w => exact ⟨m,w,.refl m,normalDevelopment_iff.mp e⟩

theorem path : ∃ a c w, Develop (program b inputs) a ∧ Develop a c ∧
    Develop c w ∧ redexes w = 0 := by
  apply NestPath.three (by decide) (by decide)
  intro a h
  simp only [inputs,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl <;> exact ⟨by decide,tested (by decide)⟩

/-- P(A) = ∀R.A → R and Q(A) = P(P(A)). -/
def P (a : Ty) := Ty.all .star (.arr (a.rename Nat.succ) (.var 0))
abbrev Q (a : Ty) := P (P a)
abbrev idTy := Ty.all .star (.arr (.var 0) (.var 0))
abbrev p := Ty.all .star (.arr (.arr (Q (.var 0)) (Q (.var 0))) (Q (.var 0)))

private theorem kP (ha : F1.HasKind d a .star) : F1.HasKind d (P a) .star :=
  .all (.arr (F1.Boundary.kind_rename ha (fun {_ _} h => h)) (.var rfl))

private theorem useP (h : F1.HasType [] g m (P a)) (kr : F1.HasKind [] r .star) :
    F1.HasType [] g m (.arr a r) := by
  have hi := F1.HasType.inst h kr
  change F1.HasType [] g m (.arr (instantiate (a.rename Nat.succ) r) r) at hi
  have eq : instantiate (a.rename Nat.succ) r = a := by
    unfold instantiate
    rw [ConversionCore.tySR]
    exact ConversionCore.tyIdentity a
  rwa [eq] at hi

private theorem atIndex (hf : F1.HasType [] g f p) (ka : F1.HasKind [] a .star) :
    F1.HasType [] g f (.arr (.arr (Q a) (Q a)) (Q a)) := by
  have eq : instantiate (Q (.var 0)) a = Q a := by
    change Ty.all .star (.arr (.all .star (.arr ((a.rename Nat.succ).rename Nat.succ)
      (.var 0))) (.var 0)) = Q a
    simp only [Q,P,Ty.rename,ConversionCore.tyRR]
    rfl
  have hi := F1.HasType.inst hf ka
  change F1.HasType [] g f (.arr (.arr (instantiate (Q (.var 0)) a)
    (instantiate (Q (.var 0)) a)) (instantiate (Q (.var 0)) a)) at hi
  rwa [eq] at hi

/-- At index A the caller needs Q(A) → Q(A). Ask the inner call for
Q(P(A)) = P(Q(A)) and choose its result type R to be Q(A).
This works for arbitrary terms f and m at the indicated types. -/
theorem iterate (hf : F1.HasType [] g f p) (hm : F1.HasType [] g m idTy)
    (k : Nat) (ka : F1.HasKind [] a .star) :
    F1.HasType [] g (chain f (k+1) m) (Q a) := by
  induction k generalizing a with
  | zero => exact .app (atIndex hf ka) (.inst hm (kP (kP ka)))
  | succ j ih =>
    exact .app (atIndex hf ka) (useP (a := Q a) (ih (kP ka)) (kP (kP ka)))

private theorem kb : F1.HasKind d bottom .star := .all (.var rfl)

/-- U itself has the single closed type p when z has type ⊥. -/
theorem supply : F1.HasType [] (context 1) (.lam b) p := by
  have kA : F1.HasKind [.star] (.var 0) .star := .var rfl
  have kQ := kP (kP kA)
  have hx : F1.HasType [.star] [.arr (Q (.var 0)) (Q (.var 0)),bottom] x
      (.arr (Q (.var 0)) (Q (.var 0))) := .var rfl (.arr kQ kQ)
  -- Under the fresh result R and y : P(A), A now has index 1.
  let g := [P (.var 1),Ty.arr (Q (.var 1)) (Q (.var 1)),bottom]
  have ka : F1.HasKind [.star,.star] (.var 1) .star := .var rfl
  have kr : F1.HasKind [.star,.star] (.var 0) .star := .var rfl
  have kq := kP (kP ka)
  have hy : F1.HasType [.star,.star] g x (P (.var 1)) := .var rfl (kP ka)
  have hx' : F1.HasType [.star,.star] g y (.arr (Q (.var 1)) (Q (.var 1))) :=
    .var rfl (.arr kq kq)
  have hz : F1.HasType [.star,.star] g z bottom := .var rfl kb
  have hzP : F1.HasType [.star,.star] g z (P (.var 1)) := .inst hz (kP ka)
  have hzQ : F1.HasType [.star,.star] g z (Q (.var 1)) := .inst hz kq
  have arg : F1.HasType [.star,.star] g (.app (.app y z) z) (.var 1) :=
    .app (.inst (.app hx' hzQ) ka) hzP
  have res : F1.HasType [.star,.star] g (.app x (.app (.app y z) z)) (.var 0) :=
    .app (.inst hy kr) arg
  exact .gen (.lam (.arr kQ kQ) (.app hx (.gen (.lam (kP ka) res))))

/-- Here *every* one-call input has the identity type, even if the
original term and its first development contain redexes. The occurrence
(x z) z excludes a two-lambda input. The occurrence x (λy. ...) excludes
an input calling its own parameter. These tests apply to the normal image. -/
theorem input (ok : Ends b 1 m) (sz : freeWidth m ≤ n) :
    F1.HasType [] (context n) m idTy := by
  obtain ⟨V,w,first,last,nf⟩ := ok
  change Develop (inst b V) w at last
  have used : 0 < occurrences 0 b := by decide
  have norm : redexes b = 0 := by decide
  have act : BatchSpec.Active (.lam b) := by
    change redexes (inst b I) ≠ 0
    decide
  obtain ⟨W,next,nw,same⟩ := BatchAdvance.recover used last nf
  have offer := BatchFull.supplies norm act first next nw last nf sz
  have lim := BatchShape.limits (v := W) norm ⟨nw,w,same,nf⟩
  apply NestIdentity.offer_id offer
  · intro ret
    exact lim.2.1.2.1.2.2.1 ret ⟨_,rfl⟩
  · intro hit
    exact (lim.2.2.2 rfl hit).1 _ rfl

/-- Only the one-call test is needed to type any positive number of
uses. The very same p works at every width and for every list. -/
theorem shared (xs : List (Nat × Term)) (n : Nat)
    (ok : ∀ a ∈ xs, 0 < a.1 ∧ Ends b 1 a.2 ∧ freeWidth a.2 ≤ n+1) :
    F1.HasType [] (context (n+1)) (.lam b) p ∧
      F1.HasType [] (p :: context (n+1)) (body xs) bottom := by
  have src := FreeOperand.grow supply (show 1 ≤ n+1 by omega)
  refine ⟨src,?_⟩
  have hd : F1.HasType [] (p :: context (n+1)) x p :=
    .var rfl (F1.Boundary.typing_is_proper src)
  induction xs with
  | nil => exact .var rfl kb
  | cons a xs ih =>
    obtain ⟨j,m⟩ := a
    have prior := ih (fun u h => ok u (by simp [h]))
    obtain ⟨pos,good,sz⟩ := ok (j,m) (by simp)
    cases j with
    | zero => exact (Nat.lt_irrefl _ pos).elim
    | succ j =>
      have hm := SubjectPreservation.typing_weaken_head (input good sz) p
      have call := iterate hd hm j kb
      exact .app (.inst prior (.arr (F1.Boundary.typing_is_proper call) kb)) call

private theorem one (h : Ends b (j+1) m) : Ends b 1 m := by
  induction j with
  | zero => exact h
  | succ _ ih => exact ih (NestPath.shorter (by decide) h)

/-- Exact Q191 client for this U. The reduction path still requires
successful developments at the requested depths. -/
theorem own_tests (xs : List (Nat × Term)) (n : Nat) (ne : xs ≠ [])
    (ok : ∀ a ∈ xs, 0 < a.1 ∧ Ends b a.1 a.2 ∧ freeWidth a.2 ≤ n+1) :
    F1.HasType [] (context (n+1)) (program b xs) bottom ∧
    ∃ a c w, Develop (program b xs) a ∧ Develop a c ∧ Develop c w ∧ redexes w = 0 := by
  refine ⟨?_,NestPath.three (by decide) ne
    (fun a h => ⟨(ok a h).1,(ok a h).2.1⟩)⟩
  obtain ⟨src,use⟩ := shared xs n (by
    intro a mem
    obtain ⟨pos,good,sz⟩ := ok a mem
    refine ⟨pos,?_,sz⟩
    cases eq : a.1 with
    | zero => omega
    | succ j =>
      rw [eq] at good
      exact one good)
  exact .app (.lam (F1.Boundary.typing_is_proper src) use) src

-- Check the raw syntax, including the shift of the free z under d.
example : body inputs = .app (.app y (.app x (.app x (.lam (.app z x))))) (.app x I) := rfl
example : freeWidth (.lam (program b inputs)) = 0 := by decide

theorem closed : F1.HasType [] [] (.lam (program b inputs)) (.arr bottom bottom) := by
  let g := [p,bottom]
  have kp := F1.Boundary.typing_is_proper supply
  have hd : F1.HasType [] g x p := .var rfl kp
  have hz : F1.HasType [] g y bottom := .var rfl kb
  have hi : F1.HasType [] g (rename Nat.succ I) idTy :=
    .gen (.lam (.var rfl) (.var rfl (.var rfl)))
  have ka : F1.HasKind [.star] (.var 0) .star := .var rfl
  have he : F1.HasType [] g (rename Nat.succ E) idTy :=
    .gen (.lam ka (.app (.inst (.var rfl kb) (.arr ka ka)) (.var rfl ka)))
  have h1 := iterate hd hi 0 kb
  have h2 := iterate hd he 1 kb
  have consume := F1.HasKind.arr (kP (kP (kb (d := [])))) kb
  have hb : F1.HasType [] g (body inputs) bottom :=
    .app (.inst (.app (.inst hz consume) h2) consume) h1
  exact .lam kb (.app (.lam kp hb) supply)

#print axioms fails
#print axioms path
#print axioms iterate
#print axioms supply
#print axioms input
#print axioms shared
#print axioms own_tests
#print axioms closed
end NestIndex
