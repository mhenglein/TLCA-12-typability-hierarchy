import FrontierResearch.Lowering.NestSpec

namespace FrontierResearch.Lowering.NestFlat

open Problem5 Problem5.Omega Subject SingleRedex FixedOperator
open CriticalDemands (context)
open FreeHeadLowering (bottom)
open NormalHead (Develop)
open BatchSpec (Active Returns Limits)
open Batch (Offers)
open CriticalPositiveCall (declaration)
open UniformArrowOperand (calls)

private theorem kb : F1.HasKind d bottom .star := .all (.var rfl)

private abbrev arrow := Ty.arr bottom bottom
private abbrev poly := Ty.all .star (.arr (.var 0) bottom)

private def FlatEnv (d : List Kind) (g : List Ty) (i : Nat) (dom : Ty) (m : Term) : Prop :=
  ∀ j, j < freeWidth m →
    F1.HasType d g (.var j) (if j = i then .arr dom bottom else bottom)

private theorem flat_type {d : List Kind} {dom : Ty}
    (kdom : F1.HasKind d dom .star) (active : Active v) (nf : redexes m = 0)
    (lim : Limits v i m) (env : FlatEnv d g i dom m) :
    ∃ t, F1.HasType d g m t ∧
      ((∀ c, m ≠ .lam c) → m ≠ .var i →
        F1.HasType d g m bottom) := by
  induction m generalizing i g with
  | var j =>
    by_cases eq : j = i
    · subst j
      refine ⟨.arr dom bottom,by simpa using env i (Nat.lt_succ_self i),?_⟩
      intro _ h
      exact (h rfl).elim
    · refine ⟨bottom,by simpa [eq] using env j (Nat.lt_succ_self j),?_⟩
      intro _ _
      simpa [eq] using env j (Nat.lt_succ_self j)
  | lam b ih =>
    have sub : FlatEnv d (bottom :: g) (i+1) dom b := by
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
    have left : FlatEnv d g i dom f := fun j h =>
      env j (Nat.lt_of_lt_of_le h (Nat.le_max_left ..))
    have right : FlatEnv d g i dom a := fun j h =>
      env j (Nat.lt_of_lt_of_le h (Nat.le_max_right ..))
    obtain ⟨tf,hf,hfb⟩ := ihf (i := i) (g := g) fnf lf left
    obtain ⟨ta,ha,hab⟩ := iha (i := i) (g := g) anf la right
    by_cases eq : f = .var i
    · subst f
      have head := env i (by simp only [freeWidth] at *; omega)
      rw [if_pos rfl] at head
      obtain ⟨noLam,noVar,_⟩ := call rfl active
      have arg := hab noLam noVar
      have appTy : F1.HasType d g (.app (.var i) a) bottom :=
        .app head (.inst arg kdom)
      exact ⟨bottom,appTy,by
        intro _ _
        exact appTy⟩
    · have head := hfb fnot eq
      have kt := F1.Boundary.typing_is_proper ha
      have appTy : F1.HasType d g (.app f a) bottom :=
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
  let arrowEnv : FlatEnv [] (bottom :: arrow :: context n) 1 bottom c := by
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
  obtain ⟨_,_,hflat⟩ := flat_type (m := c) (i := 1) (dom := bottom)
    (g := bottom :: arrow :: context n) kb active cnf lim arrowEnv
  have cty := hflat nonlam xne
  apply F1.HasType.lam (.arr kb kb)
  apply F1.HasType.lam kb
  exact cty

theorem direct_operator (active : Active v) (lim : Limits v 0 b)
    (once : BatchSpec.Once 0 b) (nf : redexes b = 0) (width : freeWidth b ≤ n+1) :
    F1.HasType [] (context n) (.lam b) (.arr arrow bottom) := by
  have env : FlatEnv [] (arrow :: context n) 0 bottom b := by
    rintro (_|j) lt
    · exact .var rfl (.arr kb kb)
    · exact .var (by simp [context,show j < n by omega]) kb
  obtain ⟨_,_,res⟩ := flat_type (dom := bottom) kb active nf lim env
  obtain ⟨a,rfl⟩ := once
  exact .lam (.arr kb kb) (res (by simp) (by simp))

/-- An active eligible image allows any proper domain for the parameter.
The universal domain is useful when the operator is supplied to itself. -/
theorem universal_operator (active : Active v) (lim : Limits v 0 b)
    (nonlam : ∀ c, b ≠ .lam c) (xne : b ≠ .var 0)
    (nf : redexes b = 0) :
    ∀ n, freeWidth (.lam b) ≤ n →
      F1.HasType [] (context n) (.lam b)
        (.all .star (.arr (.arr (.var 0) bottom) bottom)) := by
  intro n size
  have width : freeWidth b ≤ n+1 := by
    simp only [freeWidth] at size
    omega
  let env : FlatEnv [.star] (.arr (.var 0) bottom :: context n) 0 (.var 0) b := by
    intro j h
    cases j with
    | zero => exact .var rfl (.arr (.var rfl) kb)
    | succ j => exact .var (by simp [context,show j < n by omega]) kb
  have cnf : redexes b = 0 := nf
  obtain ⟨_,_,res⟩ := flat_type (d := [.star]) (dom := .var 0)
    (.var rfl) active cnf lim env
  have body : F1.HasType [.star] (context n) (.lam b)
      (.arr (.arr (.var 0) bottom) bottom) :=
    .lam (.arr (.var rfl) kb) (res nonlam xne)
  have ctx : (context n).map (Ty.rename Nat.succ) = context n := by
    simp [context,bottom,Ty.rename,upRen]
  have inner : F1.HasType [.star] ((context n).map (Ty.rename Nat.succ))
      (.lam b) (.arr (.arr (.var 0) bottom) bottom) := by
    rw [ctx]
    exact body
  exact .gen inner

private def PolyEnv (g : List Ty) (x y : Nat) (m : Term) : Prop :=
  ∀ j, j < freeWidth m →
    F1.HasType [.star] g (.var j)
      (if j = x then poly else if j = y then .var 0 else bottom)

private theorem poly_type (passive : calls y m = false) (nf : redexes m = 0)
    (env : PolyEnv g x y m) :
    ∃ t, F1.HasType [.star] g m t ∧
      ((∀ c, m ≠ .lam c) → m ≠ .var x → m ≠ .var y →
        F1.HasType [.star] g m bottom) := by
  induction m generalizing x y g with
  | var j =>
    refine ⟨if j = x then poly else if j = y then .var 0 else bottom,
      by simpa using env j (Nat.lt_succ_self j),?_⟩
    intro _ hx hy
    by_cases eX : j = x
    · exact (hx (congrArg Term.var eX)).elim
    by_cases eY : j = y
    · exact (hy (congrArg Term.var eY)).elim
    · simpa [eX,eY] using env j (Nat.lt_succ_self j)
  | lam b ih =>
    have sub : PolyEnv (bottom :: g) (x+1) (y+1) b := by
      intro j lt
      cases j with
      | zero => exact .var rfl (.all (.var rfl))
      | succ j =>
        have prev := env j (by simp only [freeWidth] at lt ⊢; omega)
        simpa only [Nat.succ.injEq, rename] using
          SubjectPreservation.typing_weaken_head prev bottom
    have pass : calls (y+1) b = false := by
      simpa [calls] using passive
    obtain ⟨t,typed,_⟩ := ih (x := x+1) (y := y+1)
      pass (by simpa only [redexes] using nf) sub
    refine ⟨.arr bottom t,.lam (.all (.var rfl)) typed,?_⟩
    intro noLam _ _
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
    have passsplit : (f ≠ .var y ∧ calls y f = false) ∧
        calls y a = false := by
      simpa [calls] using passive
    obtain ⟨⟨fny,passf⟩,passa⟩ := passsplit
    have left : PolyEnv g x y f := fun j h =>
      env j (Nat.lt_of_lt_of_le h (Nat.le_max_left ..))
    have right : PolyEnv g x y a := fun j h =>
      env j (Nat.lt_of_lt_of_le h (Nat.le_max_right ..))
    obtain ⟨tf,hf,hfb⟩ := ihf (x := x) (y := y) passf fnf left
    obtain ⟨ta,ha,hab⟩ := iha (x := x) (y := y) passa anf right
    by_cases ex : f = .var x
    · subst f
      have head := env x (by simp only [freeWidth] at *; omega)
      rw [if_pos rfl] at head
      have kt := F1.Boundary.typing_is_proper ha
      have appTy : F1.HasType [.star] g (.app (.var x) a) bottom :=
        .app (.inst head kt) ha
      exact ⟨bottom,appTy,by
        intro _ _ _
        exact appTy⟩
    · by_cases ey : f = .var y
      · subst f
        exact (fny rfl).elim
      · have head := hfb fnot ex ey
        have kt := F1.Boundary.typing_is_proper ha
        have appTy : F1.HasType [.star] g (.app f a) bottom :=
          .app (.inst head (.arr kt (.all (.var rfl)))) ha
        exact ⟨bottom,appTy,by
          intro _ _ _
          exact appTy⟩

theorem passive_poly_operator (nf : redexes (.lam c) = 0)
    (passive : calls 0 c = false) (nonlam : ∀ d, c ≠ .lam d)
    (xne : c ≠ .var 1) (yne : c ≠ .var 0) :
    ∀ n, freeWidth (.lam (.lam c)) ≤ n →
      F1.HasType [] (context n) (.lam (.lam c)) (.arr poly poly) := by
  intro n size
  let env : PolyEnv (.var 0 :: poly :: context n) 1 0 c := by
    intro j h
    cases j with
    | zero => exact .var rfl (.var rfl)
    | succ j =>
      cases j with
      | zero => exact .var rfl (.all (.arr (.var rfl) (.all (.var rfl))))
      | succ j =>
        have cwidth : freeWidth c ≤ n+2 := by
          simp only [freeWidth] at size
          omega
        have h2 : j + 2 < freeWidth c := by simpa only [freeWidth] using h
        have slot : j < n := by omega
        exact .var (by simp [context,slot]) (.all (.var rfl))
  have cnf : redexes c = 0 := by simpa [redexes] using nf
  obtain ⟨_,_,hflat⟩ := poly_type (m := c) (x := 1) (y := 0)
    passive cnf env
  have cty := hflat nonlam xne yne
  have body : F1.HasType [] (poly :: context n) (.lam c) poly := by
    have inner0 : F1.HasType [.star] (poly :: context n)
        (.lam c) (.arr (.var 0) bottom) :=
      .lam (.var rfl) cty
    have eqctx : (poly :: context n).map (Ty.rename Nat.succ) =
        poly :: context n := by
      simp [poly, context, bottom, Ty.rename, upRen]
    have inner : F1.HasType [.star]
        ((poly :: context n).map (Ty.rename Nat.succ))
        (.lam c) (.arr (.var 0) bottom) := by
      rw [eqctx]
      exact inner0
    simpa [poly] using (F1.HasType.gen inner)
  exact .lam (by exact .all (.arr (.var rfl) (.all (.var rfl)))) body

end FrontierResearch.Lowering.NestFlat
