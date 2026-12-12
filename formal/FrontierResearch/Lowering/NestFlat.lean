import FrontierResearch.Lowering.NestSpec

namespace FrontierResearch.Lowering.NestFlat

open Problem5 Problem5.Omega Subject SingleRedex FixedOperator
open CriticalDemands (context)
open FreeHeadLowering (bottom)
open NormalHead (Develop)
open BatchSpec (Active Returns Limits)
open Batch (Offers)
open CriticalPositiveCall (declaration)

private theorem kb : F1.HasKind d bottom .star := .all (.var rfl)

private abbrev arrow := Ty.arr bottom bottom

private def FlatEnv (g : List Ty) (i : Nat) (m : Term) : Prop :=
  ∀ j, j < freeWidth m →
    F1.HasType [] g (.var j) (if j = i then arrow else bottom)

private theorem flat_type (active : Active v) (nf : redexes m = 0)
    (lim : Limits v i m) (env : FlatEnv g i m) :
    ∃ t, F1.HasType [] g m t ∧
      ((∀ c, m ≠ .lam c) → m ≠ .var i →
        F1.HasType [] g m bottom) := by
  induction m generalizing i g with
  | var j =>
    by_cases eq : j = i
    · subst j
      refine ⟨arrow,by simpa using env i (Nat.lt_succ_self i),?_⟩
      intro _ h
      exact (h rfl).elim
    · refine ⟨bottom,by simpa [eq] using env j (Nat.lt_succ_self j),?_⟩
      intro _ _
      simpa [eq] using env j (Nat.lt_succ_self j)
  | lam b ih =>
    have sub : FlatEnv (bottom :: g) (i+1) b := by
      intro j lt
      cases j with
      | zero => exact .var rfl kb
      | succ j =>
        have prev := env j (by simp only [freeWidth] at lt ⊢; omega)
        simpa only [Nat.succ.injEq, rename] using
          SubjectPreservation.typing_weaken_head prev bottom
    obtain ⟨t,typed,_⟩ := ih (i := i+1) (g := bottom :: g)
      (by simpa only [redexes] using nf) lim sub
    refine ⟨.arr bottom t,.lam kb typed,?_⟩
    intro noLam _
    exact (noLam _ rfl).elim
  | app f a ihf iha =>
    unfold redexes at nf
    obtain ⟨fnf,anf,fnot⟩ : redexes f = 0 ∧ redexes a = 0 ∧
        ∀ c, f ≠ .lam c := by
      refine ⟨by omega,by omega,?_⟩
      intro c eq
      subst f
      change 1 + redexes (.lam c) + redexes a = 0 at nf
      omega
    obtain ⟨lf,la,_,call⟩ := lim
    have left : FlatEnv g i f := fun j h =>
      env j (Nat.lt_of_lt_of_le h (Nat.le_max_left ..))
    have right : FlatEnv g i a := fun j h =>
      env j (Nat.lt_of_lt_of_le h (Nat.le_max_right ..))
    obtain ⟨tf,hf,hfb⟩ := ihf (i := i) (g := g) fnf lf left
    obtain ⟨ta,ha,hab⟩ := iha (i := i) (g := g) anf la right
    by_cases eq : f = .var i
    · subst f
      have head := env i (by simp only [freeWidth] at *; omega)
      rw [if_pos rfl] at head
      obtain ⟨noLam,noVar,_⟩ := call rfl active
      have arg := hab noLam noVar
      have appTy : F1.HasType [] g (.app (.var i) a) bottom := .app head arg
      exact ⟨bottom,appTy,by
        intro _ _
        exact appTy⟩
    · have head := hfb fnot eq
      have kt := F1.Boundary.typing_is_proper ha
      have appTy : F1.HasType [] g (.app f a) bottom :=
        .app (.inst head (.arr kt kb)) ha
      exact ⟨bottom,appTy,by
        intro _ _
        exact appTy⟩

theorem flat_operator (active : Active v) (lim : Limits v 1 c)
    (nonlam : ∀ d, c ≠ .lam d) (xne : c ≠ .var 1)
    (nf : redexes (.lam c) = 0) :
    ∀ n, freeWidth (.lam (.lam c)) ≤ n →
      F1.HasType [] (context n) (.lam (.lam c)) (.arr arrow arrow) := by
  intro n size
  let arrowEnv : FlatEnv (bottom :: arrow :: context n) 1 c := by
    intro j h
    cases j with
    | zero => exact .var rfl kb
    | succ j =>
      cases j with
      | zero => exact .var rfl (.arr kb kb)
      | succ j =>
        have slot : j < n := by
          have cwidth : freeWidth c ≤ n+2 := by
            simp only [freeWidth] at size
            omega
          have h2 : j + 2 < freeWidth c := by simpa only [freeWidth] using h
          omega
        exact .var (by simp [context,slot]) kb
  have cnf : redexes c = 0 := by simpa [redexes] using nf
  obtain ⟨_,_,hflat⟩ := flat_type (m := c) (i := 1)
    (g := bottom :: arrow :: context n) active cnf lim arrowEnv
  have cty := hflat nonlam xne
  apply F1.HasType.lam (.arr kb kb)
  apply F1.HasType.lam kb
  exact cty

end FrontierResearch.Lowering.NestFlat
