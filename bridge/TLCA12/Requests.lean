import TLCA12.Consequences
import FrontierResearch.Lowering.ProbeSharing
import FrontierResearch.Lowering.BareIdentity
import FrontierResearch.Lowering.IdentityClientTraces

/-! Existing exact criteria turn a typing of the whole call into a witness
for the existential questions #121, #132 and #162. -/
namespace TLCA12.Requests
open FrontierResearch.Problem5 FrontierResearch.Problem5.Omega
open FrontierResearch.Lowering
open CriticalDemands (Reads)
open CriticalAlignment (ClosedCommon)
open SingleRedex (freeWidth)

abbrev call (b u : Term) (vs : List Term) := Splice.apps (.app (.lam b) u) vs

/-- Pick a result in the uniform context before reading any requests. -/
private theorem choose (h : Omega.Typable m) :
    ∃ t, F1.HasType [] (CriticalDemands.context (freeWidth m)) m t :=
  CriticalHead.common_context (TLCA12.collapse m h) (Nat.le_refl _)

/-- One marked derivation has a common closed declaration. There is no
requirement to serve requests from an arbitrary, preselected derivation. -/
theorem compatible (hu : u = Term.identity ∨ u = Term.kestrel)
    (h : Omega.Typable (call b u vs)) :
    ∃ t xs, Reads (freeWidth (call b u vs)) b u [] vs t xs ∧ ClosedCommon u xs := by
  obtain ⟨t, ht⟩ := choose h
  refine ⟨t, ?_⟩
  rcases hu with rfl | rfl
  · exact (CriticalAlignment.identity_iff (d := []) trivial).mp ht
  · exact (CriticalAlignment.kestrel_iff (d := []) trivial).mp ht

/-- Count the selected entries, including uses under binders. -/
theorem twoBare (h : Omega.Typable (call b Term.identity vs)) (two : BareIdentity.count 0 b = 2) :
    ∃ t xs, Reads (freeWidth (call b Term.identity vs)) b Term.identity [] vs t xs ∧
      (BareIdentity.bareRequests 0 b xs).length = 2 ∧
      ClosedCommon Term.identity (BareIdentity.bareRequests 0 b xs) := by
  obtain ⟨t, ht⟩ := choose h
  obtain ⟨xs, r, common⟩ := (BareIdentity.exact_iff (d := []) trivial).mp ht
  exact ⟨t, xs, r, (BareIdentity.requests r trivial).1.trans two, common⟩

/-- The open probe N has a free receiver. In any sufficiently long
uniform context the requested inner prefixes can all agree. -/
theorem probe (h : Omega.Typable (call b DomainProbe.subject vs))
    (scope : freeWidth (call b DomainProbe.subject vs) ≤ n) (one : 1 ≤ n) :
    ∃ t xs r, Reads n b DomainProbe.subject [] vs t xs ∧
      ∀ a ∈ xs, ProbeRequests.Request r [] a := by
  obtain ⟨t, ht⟩ := CriticalHead.common_context (TLCA12.collapse _ h) scope
  obtain ⟨xs, read, common⟩ := (CriticalDemands.original_iff (d := []) trivial).mp ht
  obtain ⟨r, all⟩ := (ProbeSharing.common_iff one).mp common
  exact ⟨t, xs, r, read, all⟩

/-- (λx h. h x x) I really meets the two premises, in empty contexts. -/
theorem control :
    Omega.Typable (call IdentityClientTraces.twoUseBody Term.identity []) ∧
    BareIdentity.count 0 IdentityClientTraces.twoUseBody = 2 := by
  let U := Ty.all .star (.arr (.var 0) (.var 0))
  let H := Ty.arr U (.arr U U)
  have ku : HasKind [] U .star := .all (.arr (.var rfl) (.var rfl))
  have kh : HasKind [] H .star := .arr ku (.arr ku ku)
  have x : HasType [] [H,U] (.var 1) U := .var rfl ku
  have f : HasType [] [H,U] (.var 0) H := .var rfl kh
  refine ⟨⟨[], [], .arr H U, by simp, ?_⟩, by decide⟩
  exact .app (.lam ku (.lam kh (.app (.app f x) x))) Omega.polymorphicIdentity

end TLCA12.Requests
