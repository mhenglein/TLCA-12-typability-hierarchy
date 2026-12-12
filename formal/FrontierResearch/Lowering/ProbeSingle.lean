import FrontierResearch.Lowering.ProbeSelfCalls

/-! Keep the old type where a rigid operator needs it. Elsewhere
the local receivers may change type along with the parameter. -/
namespace FrontierResearch.Lowering.ProbeSingle

open Problem5 Problem5.Omega ProbeSelfInput
open FreeHeadLowering (bottom)
open ArrowPrefixes ProbePadding SingleRedex

/-- Keep the old declaration, allow any type, or allow any first
argument. The latter two use ⊥ and ∀F.F ⊥ … ⊥ → ⊥ respectively. -/
inductive Role where
  | keep | any | call
  deriving DecidableEq

def push (r : Role) (env : Nat → Role) : Nat → Role
  | 0 => r
  | i+1 => env i

/-- A spine headed by a variable that can take any first argument. -/
def accepts (env : Nat → Role) : Term → Bool
  | .var i => decide (env i ≠ .keep)
  | .lam _ => false
  | .app f _ => accepts env f

/-- Strict positions must keep their result. All arguments of an
accepting head can be retyped. Always visit the arguments themselves. -/
def check (env : Nat → Role) (strict : Bool) : Term → Bool
  | .var i => !strict || decide (env i ≠ .call)
  | .lam m => check (push (if strict then .keep else .any) env) strict m
  | .app f v =>
    let required := !(accepts env f)
    check env required f && check env required v

def param (k : Kind) : Ty := .all k (.arr (applyBottom k (.var 0)) bottom)

private theorem kb : F1.HasKind d bottom .star := .all (.var rfl)

theorem proper (hk : F1.FirstKind k) : F1.HasKind d (param k) .star := by
  letI := hk
  exact .all (.arr (applyBottom_kind hk (.var rfl)) kb)

private theorem consume (hk : F1.FirstKind k) (h : F1.HasType d g m (param k))
    (ka : F1.HasKind d a .star) : F1.HasType d g m (.arr a bottom) := by
  have raw := F1.HasType.inst h (liveConstant_kind hk ka)
  apply F1.HasType.conv raw _ (.arr ka kb)
  apply ConversionReflection.reflect_conv (F1.Boundary.typing_is_proper raw) (.arr ka kb)
  exact .arr (slot_conversion (a := a) (σ := FiniteClients.oneSub (liveConstant k a))
    (i := 0) hk rfl) .refl

private def assign (k : Kind) (a : Ty) : Role → Ty
  | .keep => a
  | .any => bottom
  | .call => param k

private def Changed (k : Kind) (env : Nat → Role) (g e : List Ty) :=
  ∀ {i a}, g[i]? = some a → e[i]? = some (assign k a (env i))

private theorem under (h : Changed k env g e) (r : Role) :
    Changed k (push r env) (a :: g) (assign k a r :: e) := by
  intro i b slot
  cases i with
  | zero => cases slot; rfl
  | succ i => exact h slot

private theorem ren (hk : F1.FirstKind k) (h : Changed k env g e) :
    Changed k env (g.map (Ty.rename Nat.succ)) (e.map (Ty.rename Nat.succ)) := by
  intro i b slot
  rw [List.getElem?_map] at slot
  obtain ⟨a,pos,rfl⟩ := Option.map_eq_some_iff.mp slot
  have same : (param k).rename Nat.succ = param k := by
    rw [← ConversionNormal.substVarRename,Shared.closed_sub (proper hk)]
  have next := Finite.map_getElem? (Ty.rename Nat.succ) (h pos)
  cases role : env i <;> rw [role] at next
  · exact next
  · exact next
  · simpa only [assign,same] using next

/-- The rebuilt term can be used as a function from any proper A to
bottom whenever its head has a flexible declaration. -/
private theorem accept (hk : F1.FirstKind k) (changed : Changed k env g e)
    (src : F1.HasType d g m t) (dst : F1.HasType d e m u)
    (ok : accepts env m = true) (ka : F1.HasKind d a .star) :
    F1.HasType d e m (.arr a bottom) := by
  induction m generalizing t u a with
  | var i =>
    obtain ⟨b,pos⟩ : ∃ b, g[i]? = some b := by
      have bound := source_scope (F1.Embedding.hasType_embed src)
      exact ⟨_,List.getElem?_eq_getElem (show i < g.length from bound)⟩
    have slot := changed pos
    cases role : env i <;> rw [role] at slot
    · simp [accepts,role] at ok
    · exact .inst (b := .var 0) (.var slot kb) (.arr ka kb)
    · exact consume hk (.var slot (proper hk)) ka
  | lam => cases ok
  | app f v ih _ =>
    obtain ⟨_,_,op,_⟩ := ProbeCalls.operands src
    obtain ⟨_,_,fn,arg⟩ := ProbeCalls.operands dst
    have give := ih op fn ok (F1.Boundary.typing_is_proper arg)
    exact .inst (b := .var 0) (.app give arg) (.arr ka kb)

private def Replay (strict : Bool) (d : List Kind) (e : List Ty) (m : Term) (t : Ty) :=
  ∃ u, F1.HasType d e m u ∧ (strict = true → u = t)

private theorem exactType (h : Replay true d e m t) : F1.HasType d e m t := by
  obtain ⟨_,typed,same⟩ := h
  exact same rfl ▸ typed

private theorem replay (hk : F1.FirstKind k) (src : F1.HasType d g m t)
    (change : Changed k env g e) (pass : check env strict m = true) :
    Replay strict d e m t := by
  induction src generalizing strict env e with
  | @var g i t d slot kt =>
    have pos := change slot
    cases role : env i <;> rw [role] at pos
    · exact ⟨_,.var pos kt,fun _ => rfl⟩
    · exact ⟨t,.inst (b := .var 0) (.var pos kb) kt,fun _ => rfl⟩
    · exact ⟨_,.var pos (proper hk),fun h => by simp [check,h,role] at pass⟩
  | @lam d a g m t ka typed ih =>
    cases strict with
    | true =>
      have body := exactType (ih (strict := true) (under change .keep) pass)
      exact ⟨_,.lam ka body,fun _ => rfl⟩
    | false =>
      obtain ⟨_,body,_⟩ := ih (strict := false) (under change .any) pass
      exact ⟨_,.lam kb body,by simp⟩
  | @app d g f a b v fn arg l r =>
    simp only [check,Bool.and_eq_true] at pass
    cases head : accepts env f <;> rw [head] at pass
    · exact ⟨_,.app (exactType (l change pass.1)) (exactType (r change pass.2)),fun _ => rfl⟩
    · obtain ⟨_,left,_⟩ := l change pass.1
      obtain ⟨_,right,_⟩ := r change pass.2
      have chosen := accept hk change fn left head (F1.Boundary.typing_is_proper right)
      have target := F1.Boundary.typing_is_proper (F1.HasType.app fn arg)
      exact ⟨b,.inst (b := .var 0) (.app chosen right) target,fun _ => rfl⟩
  | gen _ ih =>
    obtain ⟨u,typed,same⟩ := ih (ren hk change) pass
    exact ⟨_,.gen typed,fun h => congrArg (Ty.all _) (same h)⟩
  | inst _ kt ih =>
    cases strict with
    | true => exact ⟨_,.inst (exactType (ih change pass)) kt,fun _ => rfl⟩
    | false =>
      obtain ⟨u,h,_⟩ := ih change pass
      exact ⟨u,h,by simp⟩
  | conv _ cv kt ih =>
    cases strict with
    | true => exact ⟨_,.conv (exactType (ih change pass)) cv kt,fun _ => rfl⟩
    | false =>
      obtain ⟨u,h,_⟩ := ih change pass
      exact ⟨u,h,by simp⟩

def allowed (b : Term) := check (push .call (fun _ => .any)) false b

/-- Expose the actual lambda rule. Even type operations outside the
lambda are allowed. Close any extra kind variables over the new body. -/
private theorem body (hk : F1.FirstKind k) (h : F1.HasType d g m t)
    (closed : g = []) (lam : m = .lam b) (ok : allowed b = true) :
    ∃ u, F1.HasType d [param k] b u := by
  induction h with
  | var | app => cases lam
  | lam _ typed _ =>
    cases lam
    subst_vars
    obtain ⟨_,out,_⟩ := replay hk typed (e := [param k]) (by
      intro i t pos
      cases i with
      | zero => cases pos; rfl
      | succ => simp at pos) (show check _ false _ = true from ok)
    exact ⟨_,out⟩
  | @gen q d m t g _ typed ih =>
    subst g
    obtain ⟨u,h⟩ := ih rfl lam
    have eq : (param k).rename Nat.succ = param k := by
      rw [← ConversionNormal.substVarRename,Shared.closed_sub (proper hk)]
    refine ⟨.all q u,.gen ?_⟩
    simpa only [List.map_cons,List.map_nil,eq] using h
  | inst _ _ ih | conv _ _ _ ih => exact ih closed lam

/-- No paired input type is assumed. Every existing typing of a
closed accepted lambda gives an input at every nonempty prefix. -/
theorem fit (fr : F1.FirstContext r) (ne : r ≠ []) (ok : allowed b = true)
    (h : F1.HasType d [] (.lam b) t) : Fits r d [] (.lam b) := by
  cases r with
  | nil => contradiction
  | cons k r =>
    letI : F1.FirstKind k := fr.1
    obtain ⟨u,typed⟩ := body fr.1 h rfl rfl ok
    have base := F1.HasType.lam (proper fr.1) typed
    have one : Fits [k] d [] (.lam b) := by
      let x := param k
      have same : x.rename Nat.succ = x := by
        rw [← ConversionNormal.substVarRename, Shared.closed_sub (proper fr.1)]
      have more := VacuousPrefix.add [k] ⟨fr.1,trivial⟩ base
      refine ⟨_,more,x,u.rename Nat.succ,?_,_,_,.refl⟩
      change Conv (.all k (.arr (x.rename Nat.succ) (u.rename Nat.succ))) _
      rw [same]
      exact .refl
    exact pad (l := []) (u := r) (by simp [SubjectPreservation.WellFormed]) one trivial fr.2

private theorem normal_check (all : ∀ i, env i ≠ Role.keep) (norm : redexes m = 0) :
    check env false m = true ∧ ((∀ u, m ≠ .lam u) → accepts env m = true) := by
  induction m generalizing env with
  | var i => simp [check,accepts,all]
  | lam m ih =>
    have more : ∀ i, push .any env i ≠ Role.keep := by
      intro i
      cases i with
      | zero => simp [push]
      | succ i => exact all i
    exact ⟨(ih more norm).1,fun ne => (ne _ rfl).elim⟩
  | app f v l r =>
    have op : ∀ u, f ≠ .lam u := by
      rintro u rfl
      change 1 + redexes (.lam u) + redexes v = 0 at norm
      omega
    unfold redexes at norm
    have left := l all (by omega)
    have right := r all (by omega)
    exact ⟨by simp [check,left.2 op,left.1,right.1],fun _ => left.2 op⟩

theorem normal_allowed (h : redexes b = 0) : allowed b = true := by
  apply (normal_check _ h).1
  intro i
  cases i <;> simp [push]

theorem normal (scope : freeWidth (.lam b) = 0) (h : redexes b = 0)
    (fr : F1.FirstContext r) (ne : r ≠ []) : Fits r [] [] (.lam b) := by
  obtain ⟨_,typed⟩ := FixedOperator.closed_first (m := .lam b)
    (normal_typable (m := .lam b) h) scope
  exact fit fr ne (normal_allowed h) typed

/-- Restrict the syntactic test to closed arguments so a chosen new
type is independent of all later changes to the external environment. -/
def test : Term → Bool
  | .lam b => decide (freeWidth (.lam b) = 0) && allowed b
  | _ => false

open ProbeMixed CriticalDemands DomainProbe ProbeRequests

theorem flexible (fr : F1.FirstContext r) (ne : r ≠ []) : Flexible test r := by
  intro v d a s hit _ _
  cases v with
  | var | app => cases hit
  | lam b =>
    obtain ⟨scope,ok⟩ := Bool.and_eq_true_iff.mp hit
    have cut {g} (h : F1.HasType d g (.lam b) a) : F1.HasType d [] (.lam b) a := by
      have sz : freeWidth (.lam b) = 0 := of_decide_eq_true scope
      simpa using FixedOperator.take_context (n := 0) h (Nat.le_of_eq sz)
    by_cases old : F1.HasType d [] (.lam b) a
    · obtain ⟨w,typed,shape⟩ := fit fr ne ok old
      refine ⟨_,F1.Boundary.typing_is_proper typed,shape,?_⟩
      intro g _ _
      simpa only [Subject.rename_id] using SubjectPreservation.typing_rename
        (g' := g) typed id (by simp)
    · obtain ⟨w,kw,shape,_⟩ := ProbeSelfInput.input (d := d) fr ne
      exact ⟨w,kw,shape,fun _ h => (old (cut h)).elim⟩

/-- Any number of these calls can coexist with one retained use,
unless it is forced to have an empty list in every reduct typing. -/
theorem critical (bad : CriticalHead.Critical (Splice.apps (.app (.lam b) subject) vs))
    (fd : F1.FirstContext d) (enough : 1 ≤ n) (read : Reads n b subject d vs t xs)
    (one : kept test 0 b xs = [a]) : Request [] [] a := by
  obtain ⟨r,req,no⟩ := critical_one bad fd enough read one
  by_cases ne : r ≠ []
  · exact (no (flexible (ProbeMixed.first req) ne)).elim
  · exact (Decidable.not_not.mp ne) ▸ req

end FrontierResearch.Lowering.ProbeSingle
