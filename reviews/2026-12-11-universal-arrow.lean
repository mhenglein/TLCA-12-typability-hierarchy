import FrontierResearch.Lowering.FixedCallDomain

/- An actual order-two source, a same-term F₁ target, and a negative guard. -/
namespace UniversalArrowReview
open FrontierResearch FrontierResearch.Problem5 FrontierResearch.Problem5.Omega
open FrontierResearch.Lowering Subject UniformArrowOperand CriticalDemands
private abbrev bot := FreeHeadLowering.bottom
private abbrev I := Ty.abs .star (.var 0)
private abbrev D := Ty.abs .star (.arr (.var 0) (.var 0))
private abbrev L := Ty.app (.var 0) I
private abbrev R := Ty.app (.var 0) D
private abbrev H := Ty.arr L (.arr R L)
private abbrev double : Term := .app (.var 0) (.var 0)
private def body : Term := .app (.app (.var 2) double) double
private def u : Term := discard (.var 0)
private def redex : Term := .app (.lam body) u
private def program : Term := .lam (.lam redex)
private theorem kb : F1.HasKind d bot .star := .all (.var rfl)
private theorem ks : HasKind d scheme .star := .all (.all (.arr (.var rfl) (.var rfl)))

-- λh.λz.(λx.h (x x) (x x)) (λ_.z). The two x x calls must supply H I
-- and H D respectively in this higher-order source proof.
theorem source : HasType [] [] program (.all Rigid.high (.arr H (.arr bot L))) := by
  have kl : HasKind [Rigid.high] L .star := .app (.var rfl) (.abs (.var rfl))
  have kr : HasKind [Rigid.high] R .star := .app (.var rfl) (.abs (.arr (.var rfl) (.var rfl)))
  have kh : HasKind [Rigid.high] H .star := .arr kl (.arr kr kl)
  have x : HasType [Rigid.high] [scheme,bot,H] (.var 0) scheme := .var rfl ks
  have left : HasType [Rigid.high] [scheme,bot,H] double L := .app (.inst (.inst x ks) kl) x
  have right : HasType [Rigid.high] [scheme,bot,H] double R := .app (.inst (.inst x ks) kr) x
  have producer : HasType [Rigid.high] [bot,H] u scheme := by
    apply HasType.gen
    apply HasType.gen
    apply HasType.lam (HasKind.var (i := 1) rfl)
    exact .inst (.var (a := bot) rfl (.all (.var rfl))) (.var (i := 0) rfl)
  exact .gen (.lam kh (.lam (.all (.var rfl))
    (.app (.lam ks (.app (.app (.var rfl kh) left) right)) producer)))

-- Four retained occurrences survive the earlier count. The lambda producer
-- cannot have bottom. Its one universal arrow reconstructs the original result.
theorem target : F1.HasType [] [] program (.arr bot (.arr bot bot)) ∧
    FreeArgumentDemands.count 0 body = 4 ∧ ¬ FreeOperand.AtBottom u := by
  have z : F1.HasType [] (context 2) (.var 0) bot := .var rfl kb
  have h : F1.HasType [] (context 2) (.var 1) bot := .var rfl kb
  have hu := (discard_iff 2 (.var 0)).mpr z
  have call : F1.HasType [] (context 2) (.app u u) bot :=
    .app (specialize hu (F1.Boundary.typing_is_proper hu) kb) hu
  have contractum : F1.HasType [] (context 2) (inst body u) bot :=
    .app (.app (.inst h (F1.HasKind.arr kb (.arr kb kb))) call) call
  have original := restore (d := []) (b := body) (u := u) (vs := []) trivial (.refl _) hu contractum
  exact ⟨.lam kb (.lam kb original), by decide, fun typed => FreeOperand.no_lambda typed (.refl _)⟩

-- λx.(λ_.z)(x x) is independently F₁-typable and reduces in one step
-- to λx.z. Its erased x x prevents the original from having the universal arrow.
private def guarded : Term := .lam (.app (.lam (.var 2)) double)

theorem erased_control :
    F1.Typable guarded ∧ Steps guarded u ∧ F1.HasType [] (context 1) u scheme ∧
    (∀ {d g}, (∀ a ∈ g, HasKind d a .star) → ¬ HasType d g guarded scheme) := by
  have arg : F1.HasType [] [bot,bot] double bot :=
    .app (.inst (.var (a := bot) rfl kb) (.arr kb kb)) (.var rfl kb)
  have typed : F1.HasType [] [bot] guarded (.arr bot bot) :=
    .lam kb (.app (.lam kb (.var rfl kb)) arg)
  refine ⟨⟨[],[bot],_,trivial,?_,typed⟩,.cons (.lam (.beta _ _)) (.refl _),
    (discard_iff 1 (.var 0)).mpr (.var rfl kb),?_⟩
  · intro a mem
    simp only [List.mem_singleton] at mem
    exact mem ▸ kb
  · intro d g wf impossible
    have bad : true = false := no_calls impossible wf (.refl _)
    cases bad

#print axioms source
#print axioms target
#print axioms erased_control

-- Keep the real domain U = ∀X.X→X. The erased self-application x x is
-- typable there. Every result can still be chosen independently.
private theorem guarded_fixed : F1.HasType [] (context 1) guarded (FixedCallDomain.scheme Rigid.unitTy) := by
  have ku : F1.HasKind [] Rigid.unitTy .star := .all (.arr (.var rfl) (.var rfl))
  have x : F1.HasType [] [Rigid.unitTy,bot] (.var 0) Rigid.unitTy := .var rfl ku
  have xx := F1.HasType.app (F1.HasType.inst x ku) x
  have ordinary : F1.HasType [] (context 1) guarded (.arr Rigid.unitTy bot) :=
    .lam ku (.app (.lam ku (.var rfl kb)) xx)
  exact FixedCallDomain.from_body (.beta (.outer (by decide))) ordinary

private def chain (k : Nat) := F1.Q010.iterTerm (.var 0) Term.identity k

private theorem unroll (k : Nat) : inst (chain k) guarded = F1.Q010.iterTerm guarded Term.identity k := by
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg (Term.app guarded) ih

theorem any_depth (k : Nat) :
    FreeOperand.AtBottom (.app (.lam (chain (k+1))) guarded) ∧
    Steps (.app (.lam (chain (k+1))) guarded) (.var 0) := by
  have seed : F1.HasType [] (context 1) Term.identity Rigid.unitTy :=
    .gen (.lam (.var rfl) (.var rfl (.var rfl)))
  refine ⟨⟨1, FixedCallDomain.shared guarded_fixed seed k kb⟩, .cons (.beta _ _) ?_⟩
  rw [unroll]
  exact .cons (.beta _ _) (.cons (.beta _ _) (.refl _))

#print axioms any_depth
end UniversalArrowReview
