import FrontierResearch.Lowering.MixSupply

/-!
Write x : ∀A C. C A Y → C (G A) ⊥, with Y and G bound by the
operator. C has kind ★ → ★ → ★. Its projections send t to G t
and Y to ⊥. The constant ⊥ constructor preserves a neutral result.
-/
namespace FrontierResearch.Lowering.MixChoice
open Problem5 Problem5.Omega Subject SingleRedex FixedOperator
open CriticalDemands (context)
open FreeHeadLowering (bottom)
open NormalHead (Develop)
open BatchSpec (Active Returns Ready Once Limits unary fixed flexible mixed Serves)
open Batch (Offers)
open UniformArrowOperand (calls)
open NestSpec (Pair Iterates iterate endomorphism)
open NestPath (Ends)
open NestDepth (Neutral Uniform)
open SubjectPreservation (typing_weaken_head)

private theorem kb : F1.HasKind d bottom .star := .all (.var rfl)

open MixSupply (independent)
open NestIdentity (ident)

abbrev binary := Kind.arr .star unary
abbrev kinds := [unary,Kind.star]
abbrev Y := Ty.var 1
abbrev G := Ty.var 0
private abbrev atC (t a b : Ty) := Ty.app (.app t a) b
abbrev choice := Ty.all .star (.all binary
  (.arr (atC (.var 0) (.var 1) (.var 3))
    (atC (.var 0) (.app (.var 2) (.var 1)) bottom)))
abbrev scheme (r : Ty) := Ty.all .star (.all unary (.arr choice r))

theorem kind : F1.HasKind kinds choice .star :=
  .all (.all (.arr (.app (.app (.var rfl) (.var rfl)) (.var rfl))
    (.app (.app (.var rfl) (.app (.var rfl) (.var rfl))) kb)))

private theorem ky : F1.HasKind kinds Y .star := .var rfl
private theorem kg : F1.HasKind kinds G unary := .var rfl

private abbrev fst := Ty.abs .star (.abs .star (.var 1))
private abbrev snd := Ty.abs .star (.abs .star (.var 0))
private abbrev constB := Ty.abs .star (.abs .star bottom)

private theorem drop (t c : Ty) : instantiate (t.rename Nat.succ) c = t := by
  unfold instantiate
  rw [ConversionCore.tySR]
  exact ConversionCore.tyIdentity t

private theorem first (ha : F1.HasKind kinds a .star) (hb : F1.HasKind kinds b .star) :
    F1.Conv kinds .star (atC fst a b) a := by
  have up := F1.Boundary.kind_rename (e := .star :: kinds) (r := Nat.succ) ha (fun {_ _} h => h)
  have step : F1.Conv kinds unary (.app fst a) (.abs .star (a.rename Nat.succ)) :=
    .beta (.abs (.var rfl)) ha (.abs up)
  have out : F1.HasKind kinds (instantiate (a.rename Nat.succ) b) .star := by
    rw [drop]; exact ha
  have cv := F1.Conv.trans (.app step (.refl hb)) (.beta up hb out)
  rwa [drop] at cv

private theorem second (ha : F1.HasKind kinds a .star) (hb : F1.HasKind kinds b .star) :
    F1.Conv kinds .star (atC snd a b) b := by
  have step : F1.Conv kinds unary (.app snd a) (.abs .star (.var 0)) :=
    .beta (.abs (.var rfl)) ha (.abs (.var rfl))
  exact .trans (.app step (.refl hb)) (.beta (.var rfl) hb hb)

private theorem constant (ha : F1.HasKind kinds a .star) (hb : F1.HasKind kinds b .star) :
    F1.Conv kinds .star (atC constB a b) bottom := by
  have step : F1.Conv kinds unary (.app constB a) (.abs .star bottom) :=
    .beta (.abs kb) ha (.abs kb)
  exact .trans (.app step (.refl hb)) (.beta kb hb kb)

theorem transform (fn : F1.HasType kinds g f choice) (arg : F1.HasType kinds g m t) :
    F1.HasType kinds g (.app f m) (.app G t) := by
  have kt := F1.Boundary.typing_is_proper arg
  have op := F1.HasType.inst (.inst fn kt)
    (show F1.HasKind kinds fst binary from .abs (.abs (.var rfl)))
  change F1.HasType kinds g f (.arr (atC fst (instantiate (t.rename Nat.succ) fst) Y)
    (atC fst (.app G (instantiate (t.rename Nat.succ) fst)) bottom)) at op
  rw [drop] at op
  exact .app (.conv op (.arr (first kt ky) (first (.app kg kt) kb))
    (.arr kt (.app kg kt))) arg

theorem protected_arg (fn : F1.HasType kinds g f choice) (arg : F1.HasType kinds g m Y) :
    F1.HasType kinds g (.app f m) bottom := by
  have op := F1.HasType.inst (.inst fn kb)
    (show F1.HasKind kinds snd binary from .abs (.abs (.var rfl)))
  exact .app (.conv op (.arr (second kb ky) (second (.app kg kb) kb)) (.arr ky kb)) arg

theorem preserve (fn : F1.HasType kinds g f choice) (arg : F1.HasType kinds g m bottom) :
    F1.HasType kinds g (.app f m) bottom := by
  have op := F1.HasType.inst (.inst fn kb)
    (show F1.HasKind kinds constB binary from .abs (.abs kb))
  exact .app (.conv op (.arr (constant kb ky) (constant (.app kg kb) kb)) (.arr kb kb)) arg

private theorem shift {k : Kind} (h : F1.HasType d g m p) :
    F1.HasType (k :: d) (g.map (Ty.rename Nat.succ)) m (p.rename Nat.succ) := by
  have up := F1Abstraction.type_subst (e := k :: d)
    (s := fun i => .var (Nat.succ i)) h (by intro i k look _; exact .var look)
  have rename : Ty.subst (fun i => .var (Nat.succ i)) = Ty.rename Nat.succ :=
    funext fun t => ConversionNormal.substVarRename t Nat.succ
  rwa [rename] at up

private abbrev idK := Ty.abs .star (.var 0)
private abbrev freshK := Ty.abs .star (.var 1)
private abbrev two := [Kind.star,Kind.star]
private abbrev test (y h : Ty) :=
  instantiate (choice.subst (liftSub (fun | 0 => y | n+1 => .var n))) h

/-- A supplier at the identity type works at Y = ⊥ and G A = A. -/
theorem single (val : F1.HasType [] (context n) m ident) :
    Serves n (scheme r) m := by
  intro f fn
  have op := F1.HasType.inst (.inst fn kb)
    (show F1.HasKind [] idK unary from .abs (.var rfl))
  refine ⟨_,.app op ?_⟩
  change F1.HasType [] _ _ (test bottom idK)
  apply F1.HasType.gen
  apply F1.HasType.gen
  have arg : F1.HasType [binary,.star] _ _ ident :=
    shift (k := binary) (shift (k := .star) (typing_weaken_head val (scheme r)))
  have ka : F1.HasKind [binary,.star] (.var 1) .star := .var rfl
  have kc : F1.HasKind [binary,.star] (.var 0) binary := .var rfl
  have src := F1.HasKind.app (.app kc ka) kb
  have cv : F1.Conv [binary,.star] .star (.var 1) (.app idK (.var 1)) :=
    .sym (.beta (.var rfl) ka ka)
  have changeR := F1.Conv.app (.app (.refl kc) cv) (.refl kb)
  exact .conv (.inst arg src) (.arr (.refl src) changeR)
    (.arr src (F1.conv_wellKinded changeR).2)

/-- Under fresh Y and Z, the supplier may instead be used at G A = Z. -/
private theorem independent_arg (h : F1.HasType two g m independent) :
    F1.HasType two g m (test Y freshK) := by
  apply F1.HasType.gen
  apply F1.HasType.gen
  have v : F1.HasType (binary :: .star :: two) _ _ independent :=
    shift (k := binary) (shift (k := .star) h)
  have kc : F1.HasKind (binary :: .star :: two) (.var 0) binary := .var rfl
  have src := F1.HasKind.app (.app kc (.var (i := 1) rfl)) (.var (i := 3) rfl)
  have dst := F1.HasKind.app (.app kc (.app (.abs (.var (i := 3) rfl)) (.var (i := 1) rfl))) kb
  exact .inst (.inst v src) dst

/-- The result has exactly the type required to run the argument
again, with a fresh pair of type variables on each use. -/
private theorem step (fn : F1.HasType [] g f (scheme r))
    (arg : F1.HasType [] g m independent)
    (out : (∃ t, r = .app G t) ∨ ∃ t, r = .arr Y (.app G t)) :
    F1.HasType [] g (.app f m) independent := by
  have up := shift (k := .star) (shift (k := .star) fn)
  have val := shift (k := .star) (shift (k := .star) arg)
  have op := F1.HasType.inst (.inst up (show F1.HasKind two Y .star from .var rfl))
    (show F1.HasKind two freshK unary from .abs (.var rfl))
  have res := F1.HasType.app op (independent_arg val)
  have cv {t} (kt : F1.HasKind two t .star) : F1.Conv two .star (.app freshK t) (.var 0) :=
    .beta (.var rfl) kt (.var rfl)
  let g' := (g.map (Ty.rename Nat.succ)).map (Ty.rename Nat.succ)
  rcases out with ⟨t,rfl⟩|⟨t,rfl⟩
  · have take {s} (h : F1.HasType two g' (.app f m) (.app freshK s)) :
        F1.HasType two g' (.app f m) (.var 0) := by
      cases F1.Boundary.typing_is_proper h with
      | app _ ks =>
        exact .conv h (cv ks) (.var rfl)
    have poly : F1.HasType [] g (.app f m) (.all .star bottom) := .gen (.gen (take res))
    exact .inst (.inst poly kb) (.all (.all (.arr (.var rfl) (.var rfl))))
  · have take {s} (h : F1.HasType two g' (.app f m) (.arr Y (.app freshK s))) :
        F1.HasType two g' (.app f m) (.arr Y (.var 0)) := by
      cases F1.Boundary.typing_is_proper h with
      | arr ky tail => cases tail with
        | app _ ks =>
          exact .conv h (.arr (.refl ky) (cv ks)) (.arr ky (.var rfl))
    exact .gen (.gen (take res))

theorem repeated (val : F1.HasType [] (context n) m independent)
    (out : (∃ t, r = .app G t) ∨ ∃ t, r = .arr Y (.app G t)) :
    Iterates n (scheme r) m := by
  intro f fn k
  refine iterate (fun z => F1.HasType [] (scheme r :: context n) z independent)
    (typing_weaken_head val _) ?_ k
  intro z hz
  have next := step fn hz out
  exact ⟨next,_,next⟩

end FrontierResearch.Lowering.MixChoice
