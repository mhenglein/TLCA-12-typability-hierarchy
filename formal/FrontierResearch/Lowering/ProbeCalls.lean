import FrontierResearch.Lowering.ProbePadding

/-! A family of actual calls N (λy.b) can agree on one declaration
by retyping the lambda inputs at one longer list of kinds. -/
namespace FrontierResearch.Lowering.ProbeCalls

open Problem5 Problem5.Omega
open FiniteClients (oneSub)
open ConversionCore CriticalDemands SubjectPreservation ProbePadding
open ArrowPrefixes DomainProbe ProbeRequests OpenObservations

private theorem reopen_ctx (g : List Ty) (a : Ty) :
    (g.map (Ty.rename Nat.succ)).map (Ty.subst (oneSub a)) = g := by
  induction g with
  | nil => rfl
  | cons t ts ih => simp [tySR, oneSub, tyIdentity, ih]

/-- Only the input is needed. The original result may involve
generalization, instantiation or conversion after the application. -/
theorem operands (h : F1.HasType d g (.app f x) t) :
    ∃ a b, F1.HasType d g f (.arr a b) ∧ F1.HasType d g x a := by
  generalize eq : Term.app f x = m at h
  induction h with
  | var | lam => cases eq
  | app fn arg => cases eq; exact ⟨_,_,fn,arg⟩
  | @gen q d m t g fk hb ih =>
    obtain ⟨a,b,op,arg⟩ := ih eq
    let fill := LookupHeads.firstConstant q Rigid.unitTy
    have env : ∀ {i k}, (q :: d)[i]? = some k → F1.FirstKind k →
        F1.HasKind d (oneSub fill i) k := by
      intro i k look hk
      cases i with
      | zero =>
        cases look
        exact LookupHeads.firstConstant_kind (.all (.arr (.var rfl) (.var rfl))) fk
      | succ i => exact .var look
    have op' := F1Abstraction.type_subst op env
    have arg' := F1Abstraction.type_subst arg env
    rw [reopen_ctx] at op' arg'
    exact ⟨_,_,op',arg'⟩
  | inst _ _ ih | conv _ _ _ ih => exact ih eq

theorem input (wf : WellFormed d g) (h : F1.HasType d g (.app subject v) t) :
    ∃ r, Fits r d g v := by
  obtain ⟨a,b,op,arg⟩ := operands h
  have src := F1.Embedding.hasType_embed op
  obtain ⟨r,shape⟩ := ArrowPrefixes.fix (ProbePrefixes.result src
    (fun t mem => F1.Embedding.hasKind_embed (wf t mem)))
  obtain ⟨x,y,cv,inside⟩ := shape.ends (pair_stable r)
  exact ⟨r,a,arg,x,y,cv,inside⟩

/-- Each entry can have its own kinds, local variables and result.
The body represents an actual argument λy.body. -/
structure Call where
  kinds : List Kind
  env : List Ty
  body : Term
  result : Ty

def Valid (c : Call) := F1.FirstContext c.kinds ∧ WellFormed c.kinds c.env ∧
  F1.HasType c.kinds c.env (.app subject (.lam c.body)) c.result

private def Ready (r : List Kind) (c : Call) := Fits r c.kinds c.env (.lam c.body)

private theorem align {cs : List Call} (ok : ∀ c ∈ cs, Valid c) :
    ∃ r, F1.FirstContext r ∧ ∀ c ∈ cs, Ready r c := by
  induction cs with
  | nil => exact ⟨[],trivial,by simp⟩
  | cons c cs ih =>
    obtain ⟨_,wf,h⟩ := ok c (by simp)
    obtain ⟨r,fit⟩ := input wf h
    obtain ⟨s,fs,tail⟩ := ih (fun t mem => ok t (List.mem_cons_of_mem _ mem))
    refine ⟨r ++ s,BinderMaps.first_append fit.first fs,?_⟩
    intro t mem
    rcases List.mem_cons.mp mem with rfl | mt
    · exact pad (l := []) wf fit trivial fs
    · have old := tail t mt
      have next := pad (u := []) (ok t (List.mem_cons_of_mem _ mt)).2.1 old fit.first trivial
      simpa only [Ready,List.append_nil] using next

/-- A lookup really supplies an application to the original lambda.
The new declaration is inserted ahead of the previous term context. -/
def Replays (p : Ty) (c : Call) :=
  F1.HasType c.kinds (p :: c.env)
    (.app (.var 0) (Subject.rename Nat.succ (.lam c.body))) c.result

private theorem prepare {c : Call} (valid : Valid c) (ready : Ready r c) :
    ∃ t, Request r [] t ∧ ∀ p, F1.HasKind [] p .star → Serves p t → Replays p c := by
  obtain ⟨a,typed,x,y,cv,inside⟩ := ready
  have kr := F1.Boundary.typing_is_proper valid.2.2
  have k := F1.HasKind.arr (F1.Boundary.typing_is_proper typed) kr
  have req := ProbeReflection.extract k
    (CallDichotomy.Form.arrow (law := Pair r) ⟨x,y,cv,inside⟩ .refl)
  have closed := ProbeReflection.close_request c.kinds (e := []) valid.1 (by simpa using req :
    Request r (c.kinds ++ []) (.arr a c.result))
  refine ⟨_,closed,?_⟩
  intro p kp use
  have head : F1.HasType c.kinds (p :: c.env) (.var 0) p := .var rfl (Shared.closed_kind kp)
  have out := QuantifiedClients.specialize_prefix valid.1 k Ty.var
    (fun _ _ pos _ => .var pos) (CallCompatibleIdentity.use_at use head)
  rw [tyIdentity] at out
  exact .app out (typing_weaken_head typed p)

private theorem collect {cs : List Call} (ok : ∀ c ∈ cs, Valid c) (each : ∀ c ∈ cs, Ready r c) :
    ∃ xs : List Ty, (∀ t ∈ xs, Request r [] t) ∧
      ∀ p, F1.HasKind [] p .star → (∀ t ∈ xs, Serves p t) → ∀ c ∈ cs, Replays p c := by
  induction cs with
  | nil => exact ⟨[],by simp,by simp⟩
  | cons c cs ih =>
    obtain ⟨t,req,play⟩ := prepare (ok c (by simp)) (each c (by simp))
    obtain ⟨xs,rest,calls⟩ := ih (fun a mem => ok a (List.mem_cons_of_mem _ mem))
      (fun a mem => each a (List.mem_cons_of_mem _ mem))
    refine ⟨t :: xs,?_,?_⟩
    · intro a mem
      rcases List.mem_cons.mp mem with rfl | m
      · exact req
      · exact rest a m
    · intro p kp all a mem
      rcases List.mem_cons.mp mem with rfl | m
      · exact play p kp (all t (by simp))
      · exact calls p kp (fun b hit => all b (List.mem_cons_of_mem _ hit)) a m

/-- No common source or agreement premise. Each request keeps its
exact result. The declaration is chosen after seeing the finite family. -/
theorem family {cs : List Call} (enough : 1 ≤ n) (ok : ∀ c ∈ cs, Valid c) :
    ∃ p, F1.HasType [] (context n) subject p ∧ ∀ c ∈ cs, Replays p c := by
  obtain ⟨r,_,fit⟩ := align ok
  obtain ⟨xs,all,play⟩ := collect ok fit
  obtain ⟨p,prod,use⟩ := (ProbeSharing.common_iff enough).mpr ⟨r,all⟩
  exact ⟨p,prod,play p (F1.Boundary.typing_is_proper prod) use⟩

/-- In a common uniform environment we can also supply the very same p
by N at each call, preserving the original lambda and result. -/
theorem programs {cs : List Call} (enough : 1 ≤ n) (ok : ∀ c ∈ cs, Valid c)
    (same : ∀ c ∈ cs, c.env = context n) :
    ∃ p, F1.HasType [] (context n) subject p ∧ ∀ c ∈ cs,
      Replays p c ∧ F1.HasType c.kinds c.env subject p ∧
      F1.HasType c.kinds c.env
        (.app (.lam (.app (.var 0) (Subject.rename Nat.succ (.lam c.body)))) subject) c.result := by
  obtain ⟨p,prod,each⟩ := family enough ok
  refine ⟨p,prod,?_⟩
  intro c mem
  have arg : F1.HasType c.kinds c.env subject p := by
    rw [same c mem]
    exact CriticalHead.empty_to_kinds prod
  exact ⟨each c mem,arg,.app (.lam (F1.Boundary.typing_is_proper arg) (each c mem)) arg⟩

end FrontierResearch.Lowering.ProbeCalls
