import FrontierResearch.Lowering.ProbeNested
import FrontierResearch.Lowering.FreeHeadConflict

namespace ProbeNestedReview
open FrontierResearch FrontierResearch.Problem5 FrontierResearch.Problem5.Omega
open FrontierResearch.Lowering DomainProbe ProbeRequests CriticalDemands ProbeNested
open FreeHeadLowering (bottom)
open FreeHeadConflict (Q padded)

private abbrev J := Ty.arr bottom bottom
private abbrev V := Ty.all .star J
private abbrev W := Ty.all .star (.arr V V)
private abbrev U := Ty.all .star (.arr (.var 0) (.var 0))
private abbrev T := Ty.arr (.arr J W) (.arr U U)
private abbrev inner := Term.app (.var 1) Term.identity
private abbrev b := Term.app (.var 0) (.lam inner)
private theorem kb : F1.HasKind d bottom .star := .all (.var rfl)
private theorem kj : F1.HasKind d J .star := .arr kb kb
private theorem kv : F1.HasKind d V .star := .all kj
private theorem kw : F1.HasKind d W .star := .all (.arr kv kv)
private theorem ku : F1.HasKind d U .star := .all (.arr (.var rfl) (.var rfl))
private theorem outer : Request [] [] T := .arrow trivial kb kb kw (.arr ku ku)
private theorem second : Request [.star] [] Q :=
  .all (.arrow ⟨inferInstance,trivial⟩ (.var rfl) (.var rfl)
    (.all (.arr (.var rfl) (.var rfl)))
    (.all (.arr (.all (.arr (.var rfl) (.var rfl))) (.all (.arr (.var rfl) (.var rfl))))))

-- Mark the two copies in N (λy.N I) I. Under y the inner N must
-- refer past y to the original free name. Only it receives Q.
private theorem read : Reads 1 b subject [] [Term.identity] U [T,Q] := by
  have op : BodyReads 1 subject [] [] (.var 0) T [T] :=
    .copy (ProbeRealization.of_request outer)
  have inside : BodyReads 1 subject [] [J] (.var 1) Q [Q] :=
    .copy (SubjectPreservation.typing_weaken_head padded J)
  have i : BodyReads 1 subject [] [J] Term.identity W [] :=
    .gen (.lam kv (.other (by decide) (.var rfl kv)))
  have inst : BodyReads 1 subject [] [J] (.var 1) (.arr W W) [Q] := .inst inside kb
  have arg : BodyReads 1 subject [] [J] inner W [Q] := .app inst i
  exact .app (.root (.app op (.lam kj arg))) (.gen (.lam (.var rfl) (.var rfl (.var rfl))))

theorem conflict : ¬ Common 1 subject [T,Q] := by
  intro pair
  obtain ⟨r,all⟩ := (ProbeSharing.common_iff (by decide)).mp pair
  have a := ProbeSharing.unique outer (all T (by simp))
  have c := ProbeSharing.unique second (all Q (by simp))
  cases a.trans c.symm

private theorem good : Calls 0 b := by
  simp [Calls,inner,Term.identity]

-- The old requests conflict, yet the same raw nested program works.
-- No new type is chosen for the result of either call or the tail.
theorem restored :
    F1.HasType [] [bottom] (.app (.app (.lam b) subject) Term.identity) U :=
  restore (d := []) (n := 1) trivial (by decide) good read.reduct

example (vs : List Term) : ¬ CriticalHead.Critical (Splice.apps (.app (.lam b) subject) vs) :=
  not_critical good

-- A free receiver can take the marked name directly. A locally bound
-- receiver, a bare occurrence, or a nonlambda first argument is outside.
example : Calls 0 (.app (.var 1) (.var 0)) := by
  simp [Calls,FreeHeadLowering.freeHead]
example : ¬ Calls 0 (.lam (.app (.var 0) (.var 1))) := by
  simp [Calls,FreeHeadLowering.freeHead]
example : ¬ Calls 0 (.var 0) := by simp [Calls]
example : ¬ Calls 0 (.app (.var 0) (.var 1)) := by simp [Calls]

#print axioms conflict
#print axioms restored
end ProbeNestedReview
