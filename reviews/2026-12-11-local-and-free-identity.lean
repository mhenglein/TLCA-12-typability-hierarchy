import FrontierResearch.Lowering.FixedConsumer
import FrontierResearch.Lowering.BareIdentity
import FrontierResearch.Lowering.FreeArgumentDemands

/-! Independent marked-derivation control for the free-argument filter.

The body has a free head and a genuinely local consumer:

  b = lambda k, h x (k x)

The source-side annotation records U for the direct argument of h and V for
the argument consumed by k.  The former is a free-head request; the latter is
the request that remains when the local consumer is respected.
-/
namespace Q135LocalConsumerReview

open FrontierResearch FrontierResearch.Problem5 FrontierResearch.Problem5.Omega
open FrontierResearch.Lowering
open CriticalDemands CriticalAlignment

private abbrev U := Rigid.unitTy
private abbrev V := Ty.arr U (.arr U U)
private abbrev K := Ty.arr V U
private abbrev H := Ty.arr U (.arr U U)
private abbrev resultTy := Ty.arr K U
private abbrev bot := FreeHeadLowering.bottom
private abbrev I := Term.identity

private abbrev body : Term :=
  .lam (.app (.app (.var 2) (.var 1)) (.app (.var 0) (.var 1)))

private theorem ku : F1.HasKind [] U .star := .all (.arr (.var rfl) (.var rfl))
private theorem kv : F1.HasKind [] V .star := .arr ku (.arr ku ku)
private theorem kk : F1.HasKind [] K .star := .arr kv ku
private theorem kh : F1.HasKind [] H .star := .arr ku (.arr ku ku)
private theorem kbot : F1.HasKind [] bot .star := .all (.var rfl)

private theorem idU0 : F1.HasType [] [bot] I U :=
  .gen (.lam (.var rfl) (.var rfl (.var rfl)))

private theorem idV0 : F1.HasType [] [bot] I V :=
  .lam ku (.inst (.var rfl ku) ku)

private theorem idVclosed : F1.HasType [] [] I V :=
  .lam ku (.inst (.var rfl ku) ku)

private theorem idU : F1.HasType [] [K,bot] (Subject.rename Nat.succ I) U :=
  SubjectPreservation.typing_weaken_head idU0 K

private theorem idV : F1.HasType [] [K,bot] (Subject.rename Nat.succ I) V :=
  SubjectPreservation.typing_weaken_head idV0 K

private theorem idUin : F1.HasType [] [K,bot] I U := by
  have same : Subject.rename Nat.succ I = I := by rfl
  rw [← same]
  exact idU

private theorem idVin : F1.HasType [] [K,bot] I V := by
  have same : Subject.rename Nat.succ I = I := by rfl
  rw [← same]
  exact idV

private theorem hVar : F1.HasType [] [K,bot] (.var 1) H :=
  .inst (.var (a := bot) (i := 1) (by rfl) kbot) kh

private theorem kVar : F1.HasType [] [K,bot] (.var 0) K :=
  .var (i := 0) rfl kk

private theorem localK : BodyReads 1 I [] [K] (.var 0) K [] :=
  .other (by decide) kVar

private theorem directU : BodyReads 1 I [] [K] (.var 1) U [U] := by
  apply BodyReads.copy
  simpa [liftOperand] using idU

private theorem localV : BodyReads 1 I [] [K] (.var 1) V [V] := by
  apply BodyReads.copy
  simpa [liftOperand] using idV

private theorem freeH : BodyReads 1 I [] [K] (.var 2) H [] :=
  .other (by decide) hVar

private theorem hDirect :
    BodyReads 1 I [] [K] (.app (.var 2) (.var 1)) (.arr U U) [U] :=
  .app freeH directU

private theorem kLocal :
    BodyReads 1 I [] [K] (.app (.var 0) (.var 1)) U [V] :=
  .app localK localV

private theorem inner :
    BodyReads 1 I [] [K]
      (.app (.app (.var 2) (.var 1)) (.app (.var 0) (.var 1))) U [U,V] :=
  .app hDirect kLocal

theorem reads : Reads 1 body I [] [] resultTy [U,V] :=
  .root (.lam kk inner)

/- The marked reduct keeps the two first-order typings separately. -/
theorem marked_reduct :
    F1.HasType [] [bot] (Subject.inst body I) resultTy := by
  change F1.HasType [] [bot]
    (.lam (.app (.app (.var 1) I) (.app (.var 0) I))) resultTy
  apply F1.HasType.lam kk
  exact .app (.app hVar idUin) (.app kVar idVin)

/- With only V as a shared declaration, the original redex can be typed by
   changing the free head's first input from U to V. -/
private abbrev H' := Ty.arr V (.arr U U)

private theorem kh' : F1.HasKind [] H' .star := .arr kv (.arr ku ku)

private theorem hVar' : F1.HasType [] [K,V,bot] (.var 2) H' :=
  .inst (.var (a := bot) (i := 2) (by rfl) kbot) kh'

private theorem xVar' : F1.HasType [] [K,V,bot] (.var 1) V :=
  .var (i := 1) (by rfl) kv

private theorem kVar' : F1.HasType [] [K,V,bot] (.var 0) K :=
  .var (i := 0) (by rfl) kk

private theorem restored_body :
    F1.HasType [] [V,bot] body (Ty.arr K U) := by
  apply F1.HasType.lam kk
  exact .app (.app hVar' xVar') (.app kVar' xVar')

theorem restored_original :
    F1.HasType [] [bot] (.app (.lam body) I) resultTy := by
  have outer : F1.HasType [] [bot] (.lam body) (Ty.arr V (Ty.arr K U)) :=
    .lam kv restored_body
  exact .app outer idV0

theorem onlyV_common : CriticalAlignment.ClosedCommon I [V] := by
  refine ⟨V, F1.Embedding.hasType_embed idVclosed, ?_⟩
  intro a ha
  have eq : a = V := by simpa using ha
  subst a
  exact F1.Embedding.hasType_embed (.var (i := 0) rfl kv)

theorem demand_list : CriticalAlignment.ClosedCommon I [U,V] → False := by
  rintro ⟨p,prod,calls⟩
  exact FixedConsumer.identity_demands_incompatible prod
    (calls U (by simp)) (calls V (by simp))

-- Add an actual identity call as a third argument to h. The old bare count
-- and the count for an arbitrary operand are both two.
private abbrev extended : Term :=
  .lam (.app (.app (.app (.var 2) (.var 1)) (.app (.var 0) (.var 1))) (.app (.var 1) I))

private abbrev D := Ty.arr U U
private abbrev Hthree := Ty.arr U (.arr U (.arr U U))

private theorem extendedReads : Reads 1 extended I [] [] resultTy [U,V,D] := by
  have kindH : F1.HasKind [] Hthree .star := .arr ku (.arr ku (.arr ku ku))
  have h : BodyReads 1 I [] [K] (.var 2) Hthree [] :=
    .other (by decide) (.inst (.var (a := bot) rfl kbot) kindH)
  have fn : BodyReads 1 I [] [K] (.var 1) D [D] :=
    .copy (.lam ku (.var rfl ku))
  have arg : BodyReads 1 I [] [K] I U [] := by
    apply BodyReads.gen
    apply BodyReads.lam (F1.HasKind.var (i := 0) rfl)
    exact .other (by decide) (.var rfl (.var rfl))
  exact .root (.lam kk (.app (.app (.app h directU) kLocal) (.app fn arg)))

example : BareIdentity.bareRequests 0 extended [U,V,D] = [U,V] ∧
    BareIdentity.count 0 extended = 2 ∧ FreeArgumentDemands.count 0 extended = 2 :=
  ⟨rfl, rfl, rfl⟩

example : BareIdentity.requiredCount 0 body = 1 ∧
    BareIdentity.requiredRequests 0 body [U,V] = [V] := ⟨rfl, rfl⟩

-- The old rules each retain two positions in the extended example. Filtering
-- the free argument and the actual call together leaves the local V alone.
theorem restored_extended :
    F1.HasType [] [bot] (.app (.lam extended) I) resultTy := by
  apply (BareIdentity.required_exact_iff (d := []) (n := 1) (vs := []) trivial).mpr
  exact ⟨[U,V,D], extendedReads, onlyV_common⟩

example : BareIdentity.requiredRequests 0 extended [U,V,D] = [V] ∧
    BareIdentity.requiredCount 0 extended = 1 := ⟨rfl, rfl⟩
example : BareIdentity.requiredCount 0 (.app (.var 0) (.var 0)) = 1 := rfl
example : BareIdentity.requiredCount 0 (.lam (.app (.app (.var 0) (.var 1)) (.var 1))) = 2 := rfl
example : BareIdentity.requiredCount 0 (.app (.app (.var 1) (.var 0)) (.var 0)) = 0 := rfl

example : F1.HasType [] [bot] (.app (.lam extended) I) resultTy :=
  BareIdentity.restore_required (n := 1) (vs := []) trivial (by decide) extendedReads.reduct

end Q135LocalConsumerReview

#print axioms Q135LocalConsumerReview.reads
#print axioms Q135LocalConsumerReview.marked_reduct
#print axioms Q135LocalConsumerReview.restored_original
#print axioms Q135LocalConsumerReview.onlyV_common
#print axioms Q135LocalConsumerReview.demand_list
