import FrontierResearch.Lowering.AnchoredConsumer
import FrontierResearch.Lowering.SpliceOmega

/-! Rebuild a source trace with no higher-order term instantiations when
every such call is headed by a free variable of the whole raw program. -/
namespace FrontierResearch.Lowering.FreeHeadLowering

open Problem5 Problem5.Omega OmegaTrace LocalReduction
open ConversionCore LocalKinding LocalSubstitution
open FiniteClients (oneSub)

/-- The proper type from which a variable can supply any proper type. -/
def bottom : Ty := .all .star (.var 0)

private theorem bottom_kind (d : List Kind) : HasKind d bottom .star := .all (.var rfl)

/-- Keep the nearest local binders. Give all outer free variables bottom. -/
def context : Nat → List Ty → List Ty
  | 0, g => g.map (fun _ => bottom)
  | _+1, [] => []
  | k+1, a :: g => a :: context k g

/-- Is the head of an application spine free in the whole raw program? -/
def freeHead (locals : Nat) : Term → Bool
  | .var i => decide (locals ≤ i)
  | .app f _ => freeHead locals f
  | .lam _ => false

/-- This test inspects only the input proof and its term-binder depth. -/
def admissible (locals : Nat) : Trace d g m a → Bool
  | .var _ _ => true
  | .lam _ body => admissible (locals+1) body
  | .app f u => admissible locals f && admissible locals u
  | .gen body | .conv body _ _ => admissible locals body
  | @Trace.inst _ _ m q _ _ body _ =>
    admissible locals body && (F1.firstKind q || freeHead locals m)

private theorem lookup {i : Nat} {a : Ty} {g : List Ty} (here : g[i]? = some a) (k : Nat) :
    (context k g)[i]? = some (if k ≤ i then bottom else a) := by
  induction k generalizing i g with
  | zero =>
    simpa [context] using Finite.map_getElem? (fun _ => bottom) here
  | succ k ih =>
    cases g with
    | nil => simp at here
    | cons b g =>
      cases i with
      | zero => simpa [context] using here
      | succ i => simpa [context] using ih (g := g) (i := i) here

private theorem context_shift (k : Nat) (g : List Ty) :
    context k (g.map (Ty.rename Nat.succ)) = (context k g).map (Ty.rename Nat.succ) := by
  induction k generalizing g with
  | zero => simp [context, List.map_map, Function.comp_def, bottom, Ty.rename, upRen]
  | succ k ih => cases g <;> simp [context, ih]

private abbrev Ordinary (d : List Kind) (g : List Ty) (m : Term) (a : Ty) :=
  ∃ t : Trace d g m a, firstOnly t = true

private theorem demand (h : Ordinary d g m bottom) (hk : HasKind d a .star) :
    Ordinary d g m a := by
  obtain ⟨tr,good⟩ := h
  exact ⟨Trace.inst tr hk, Bool.and_eq_true_iff.mpr ⟨good,rfl⟩⟩

private theorem shift_subst_map (g : List Ty) (s : Nat → Ty) :
    (g.map (Ty.rename Nat.succ)).map (Ty.subst (liftSub s)) =
      (g.map (Ty.subst s)).map (Ty.rename Nat.succ) := by
  induction g with
  | nil => rfl
  | cons a g ih =>
    simp only [List.map_cons, ih, List.cons.injEq, and_true]
    rw [tySR, tyRS]
    rfl

/-- Proof-level substitution preserves the kinds used by every instantiation. -/
private theorem substitute (tr : Trace d g m a) (ok : firstOnly tr = true)
    {s : Nat → Ty} (vs : Valid d e s) :
    Ordinary e (g.map (Ty.subst s)) m (a.subst s) := by
  induction tr generalizing e s with
  | var here hk => exact ⟨.var (Finite.map_getElem? _ here) (kind_subst hk vs), rfl⟩
  | lam hk body ih =>
    obtain ⟨b,good⟩ := ih ok vs
    exact ⟨.lam (kind_subst hk vs) b,good⟩
  | app f u hf hu =>
    obtain ⟨ofn, fx⟩ := hf (Bool.and_eq_true_iff.mp ok).1 vs
    obtain ⟨arg, ux⟩ := hu (Bool.and_eq_true_iff.mp ok).2 vs
    exact ⟨.app ofn arg,Bool.and_eq_true_iff.mpr ⟨fx,ux⟩⟩
  | @gen k d g m b body ih =>
    have hb := ih ok (LocalSubstitution.lift_valid (q := k) vs)
    rw [shift_subst_map] at hb
    obtain ⟨v, good⟩ := hb
    exact ⟨.gen v,good⟩
  | inst body ha ih =>
    have ⟨f,k⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨v, good⟩ := ih f vs
    rw [instSub]
    exact ⟨.inst v (kind_subst ha vs),Bool.and_eq_true_iff.mpr ⟨good,k⟩⟩
  | conv body cv hk ih =>
    obtain ⟨v,good⟩ := ih ok vs
    exact ⟨.conv v (Rigid.raw_sub cv s) (kind_subst hk vs),good⟩

private theorem drop_kind (h : Ordinary (q :: d) (g.map (Ty.rename Nat.succ)) m bottom) :
    Ordinary d g m bottom := by
  obtain ⟨v,good⟩ := h
  have back := substitute v good (single_valid (SpliceOmega.filler_kind d q))
  rw [SpliceOmega.reopen] at back
  exact back

private theorem rebuild (tr : Trace d g m a) (k : Nat) (ok : admissible k tr = true) :
    Ordinary d (context k g) m a ∧
      (freeHead k m = true → Ordinary d (context k g) m bottom) := by
  induction tr generalizing k with
  | @var g i a d here hk =>
    have slot := lookup here k
    by_cases free : k ≤ i
    · rw [if_pos free] at slot
      have bot : Ordinary d (context k g) (.var i) bottom := ⟨.var slot (bottom_kind d),rfl⟩
      exact ⟨demand bot hk, fun _ => bot⟩
    · rw [if_neg free] at slot
      exact ⟨⟨.var slot hk,rfl⟩, by simp [freeHead, free]⟩
  | lam hk body ih =>
    obtain ⟨⟨v,good⟩,_⟩ := ih (k+1) ok
    exact ⟨⟨.lam hk v,good⟩, by simp [freeHead]⟩
  | @app d g f a b u fn arg ihf ihu =>
    have ⟨ofn,oarg⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨⟨tf,hf⟩,flex⟩ := ihf k ofn
    obtain ⟨⟨tu,hu⟩,_⟩ := ihu k oarg
    refine ⟨⟨.app tf tu,Bool.and_eq_true_iff.mpr ⟨hf,hu⟩⟩, ?_⟩
    intro head
    obtain ⟨fn',ok'⟩ := demand (flex head) (HasKind.arr (proper arg.typing) (bottom_kind d))
    exact ⟨.app fn' tu,Bool.and_eq_true_iff.mpr ⟨ok',hu⟩⟩
  | @gen q d g m b body ih =>
    have parts := ih k ok
    rw [context_shift] at parts
    obtain ⟨⟨v,good⟩,flex⟩ := parts
    exact ⟨⟨.gen v, good⟩,fun head => drop_kind (flex head)⟩
  | @inst d g m q b a body hk ih =>
    have ⟨good,site⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨⟨v,hv⟩,flex⟩ := ih k good
    refine ⟨?_,flex⟩
    rcases Bool.or_eq_true_iff.mp site with ord | head
    · exact ⟨.inst v hk,Bool.and_eq_true_iff.mpr ⟨hv,ord⟩⟩
    · exact demand (flex head) (proper (HasType.inst body.typing hk))
  | conv body cv hk ih =>
    obtain ⟨⟨v,good⟩,flex⟩ := ih k ok
    exact ⟨⟨.conv v cv hk,good⟩,flex⟩

/-- Replay the same term at its original unrestricted type, with only
first-order term instantiations and one fixed declaration for each free variable. -/
theorem replay (tr : Trace d g m a) (ok : admissible 0 tr = true) :
    ∃ v : Trace d (context 0 g) m a, firstOnly v = true := (rebuild tr 0 ok).1

/-- The source-only check suffices for an F₁ typing of the original term. -/
theorem typable (tr : Trace d g m a) (ok : admissible 0 tr = true) : F1.Typable m := by
  obtain ⟨v,good⟩ := replay tr ok
  apply (typable_iff_ordinary_proof _).mpr
  refine ⟨d,context 0 g,a,?_,v,good⟩
  intro t ht
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp ht
  exact bottom_kind d

private theorem bottom_env (d : List Kind) (g : List Ty) :
    LocalTrace.Env d (context 0 g) (context 0 g) := by
  have same : LocalProjection.project (bottom_kind d) = bottom := by
    rw [LocalClasses.project_first (show F1.HasKind d bottom .star from .all (.var rfl))]
    exact key_of_normal _ (.all .var) .refl
  induction g with
  | nil => exact .nil
  | cons a g ih =>
    have step := LocalTrace.Env.cons (bottom_kind d) ih
    rwa [same] at step

private theorem first_context_cut (ctx : F1.FirstContext d) : d.map LocalProjection.cut = d := by
  induction d with
  | nil => rfl
  | cons k d ih =>
    letI : F1.FirstKind k := ctx.1
    simp only [List.map_cons, LocalClasses.cut_first, ih ctx.2]

/-- When the original result is already well-kinded in a first-order kind
context, the same result type is recovered in F₁. Free declarations may change. -/
theorem exact_result (tr : Trace d g m a) (ok : admissible 0 tr = true)
    (ctx : F1.FirstContext d) (ka : F1.HasKind d a .star) :
    F1.HasType d (context 0 g) m a := by
  obtain ⟨v,good⟩ := replay tr ok
  have low := LocalTrace.lower v (LocalClasses.covered_accepts v (firstOnly_covered v good))
    (bottom_env d g)
  rw [first_context_cut ctx, LocalClasses.project_first ka] at low
  exact .conv low (ConversionReflection.key_in_f1 ka).sym ka

private abbrev U := Rigid.unitTy
private abbrev asym := Ty.arr U (.arr U U)
private abbrev input := AnchoredConsumer.inputTy
private abbrev resultBody := Ty.arr (.app (.var 0) input) (.arr U U)
private abbrev scheme := Ty.all Rigid.high resultBody
private abbrev declared := Ty.arr U scheme
private abbrev call := Term.app (.var 1) (.var 0)

private theorem ku (d : List Kind) : HasKind d U .star := .all (.arr (.var rfl) (.var rfl))
private theorem asym_kind (d : List Kind) : HasKind d asym .star := .arr (ku d) (.arr (ku d) (ku d))
private theorem declared_kind (d : List Kind) : HasKind d declared .star :=
  .arr (ku _) (.all (.arr (.app (.var rfl) (.abs (.var rfl))) (.arr (ku _) (ku _))))

/-- In f x the high argument supplies U to a constructor occurrence in the
domain. After conversion the call returns the asymmetric type U → (U → U). -/
private def computedCall (d : List Kind) : Trace d [U, declared] call asym := by
  let result : Trace d [U, declared] call scheme :=
    .app (.var (i := 1) rfl (declared_kind d)) (.var rfl (ku d))
  let argument : HasKind d (.abs Rigid.unary U) Rigid.high := .abs (ku _)
  exact .conv (.inst result argument) (.arr .beta .refl) (asym_kind d)

/-- A second high introduction and elimination sit at the same computed call.
The free declaration f lies outside the lambda on x. -/
private def exampleTrace : Trace [] [declared] (.lam call) (.arr U asym) := by
  let gen : Trace [] [U, declared] call (.all Rigid.high asym) :=
    .gen (computedCall [Rigid.high])
  exact .lam (ku []) (.inst gen (SpliceOmega.filler_kind [] Rigid.high))

/-- Both high calls pass under the lambda. The identity lookup test rejects
the result. Rebinding the formerly free head fails the source check. -/
theorem computed_control :
    AnchoredConsumer.highCount exampleTrace = 2 ∧ firstOnly exampleTrace = false ∧
    admissible 0 exampleTrace = true ∧ IdentitySchemes.accepts (asym_kind []) = false ∧
    admissible 0 (.lam (declared_kind []) exampleTrace) = false ∧
    (∃ tr : Trace [] [bottom] (.lam call) (.arr U asym), firstOnly tr = true) ∧
    F1.HasType [] [bottom] (.lam call) (.arr U asym) ∧ F1.Typable (.lam call) := by
  have uk : F1.HasKind [] U .star := .all (.arr (.var rfl) (.var rfl))
  exact ⟨rfl,rfl,rfl,IdentitySchemes.rejects_asymmetric _,rfl,replay exampleTrace rfl,
    exact_result exampleTrace rfl trivial (.arr uk (.arr uk (.arr uk uk))),typable exampleTrace rfl⟩

end FrontierResearch.Lowering.FreeHeadLowering
