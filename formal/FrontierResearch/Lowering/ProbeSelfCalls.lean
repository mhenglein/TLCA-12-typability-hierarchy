import FrontierResearch.Lowering.ProbeMixed
import FrontierResearch.Lowering.FixedConsumer

/-! A local receiver h fixes the type A of a bare copy of N.
At the second occurrence, x is applied to Δ = λy.y y. -/
namespace FrontierResearch.Lowering.ProbeSelfCalls
open Problem5 Problem5.Omega SubjectPreservation CriticalDemands
open ArrowPrefixes ProbeRequests DomainProbe ProbeMixed
open FreeHeadLowering (bottom)

/-- (λx.λh.h x (x v)) N. In v, slot zero is h and slot one is x. -/
def client (v : Term) : Term :=
  .app (.lam (.lam (.app (.app (.var 0) (.var 1)) (.app (.var 1) v)))) subject

/-- The receiver is bound locally. We allow any result of the client
body in the source. It need not coincide with the declared output of h. -/
theorem forced (src : HasType d g (client v) (.arr (.arr a (.arr b c)) z))
    (wf : ∀ t ∈ g, HasKind d t .star) (ka : F1.HasKind d a .star) :
    ∃ r, Request r d a ∧ ∃ p u, HasType d g subject p ∧
      HasType d (.arr a (.arr b c) :: p :: g) v u ∧ Pair r u u := by
  obtain ⟨p,q,fn,prod,read⟩ := ApplicationResultRead.at_arrow.mp src
  have kp := LocalKinding.proper prod
  have f := IdentityLookup.body_at_arrow fn wf kp (LocalTrace.right (LocalKinding.proper fn))
  have outer := SharedLookup.applyUse (LookupNormalForm.of_hasType read rfl rfl) f
  have k := LocalKinding.proper outer
  have ctx : ∀ t ∈ p :: g, HasKind d t .star := by
    intro t mem
    rcases List.mem_cons.mp mem with rfl | rest
    · exact kp
    · exact wf _ rest
  have kh := LocalTrace.left k
  have body := IdentityLookup.body_at_arrow outer ctx kh (LocalTrace.right k)
  obtain ⟨_,_,left,call⟩ := ApplicationResultRead.operands body
  obtain ⟨_,_,head,bare⟩ := ApplicationResultRead.operands left
  obtain ⟨_,_,op,arg⟩ := ApplicationResultRead.operands call
  let env := Ty.arr a (.arr b c) :: p :: g
  have lookup := (SharedLookup.slot_iff kh (i := 0) (g := env) rfl).mp head
  have dom := (RigidAtoms.conv_arr_parts (SharedLookupExamples.arrow_lookup lookup)).1
  have first := (SharedLookup.slot_iff kp (i := 1) (g := env) rfl).mp
    (.conv bare dom.sym (F1.Embedding.hasKind_embed ka))
  have second := (SharedLookup.slot_iff kp (i := 1) (g := env) rfl).mp op
  obtain ⟨r,all⟩ := ProbePrefixes.shared prod wf
  exact ⟨r,ProbeReflection.extract ka (all first),p,_,prod,arg,(all second).ends (pair_stable r)⟩

private theorem inside (h : F1.HasType d [p] (.var 0) t) :
    F1.HasType d (k :: p :: g) (.var 1) t := by
  exact typing_rename h (fun _ => 1) (by
    intro i t slot
    cases i with
    | zero => exact slot
    | succ => simp at slot)

/-- Choose the new input of the call independently of the declaration
of x. Then the two requests can be joined even in an open kind context. -/
theorem supply (req : Request r d a) (kb : F1.HasKind d b .star) (kc : F1.HasKind d c .star)
    (ku : F1.HasKind d u .star) (input : Pair r u u) (arg : ∀ g, F1.HasType d g v u) :
    F1.HasType d [bottom] (client v) (.arr (.arr a (.arr b c)) c) := by
  have fresh : Pair r u b := input
  have row := ProbeReflection.extract (.arr ku kb)
    (CallDichotomy.Form.arrow (law := Pair r) fresh .refl)
  obtain ⟨p,common,bare,fn⟩ := ProbeJoin.join req row
  have prod := ProbeRealization.of_request common
  have ka := F1.Boundary.typing_is_proper (ProbeRealization.of_request req)
  have kh := F1.HasKind.arr ka (.arr kb kc)
  exact .app (.lam (F1.Boundary.typing_is_proper prod)
    (.lam kh (.app (.app (.var rfl kh) (inside bare)) (.app (inside fn) (arg _))))) prod

end FrontierResearch.Lowering.ProbeSelfCalls
