import FrontierResearch.Lowering.BareIdentity

namespace TLCA12Q129ReviewClient

open FrontierResearch FrontierResearch.Problem5 FrontierResearch.Problem5.Omega
open FrontierResearch.Lowering
open BareIdentity CriticalDemands

abbrev U : Ty := Rigid.unitTy
abbrev UU : Ty := Ty.arr U U

def xx : Term := .app (.var 0) (.var 0)

def xxLam : Term := .lam (.app (.var 1) (.var 1))

def mixed : Term :=
  .lam (.app (.app (.var 2) (.var 1)) (.app (.var 1) (.var 0)))

def nestedCalls : Term :=
  .lam (.app (.var 1) (.app (.var 1) (.app (.var 1) (.var 0))))

theorem u_kind : F1.HasKind [] U .star := by
  exact .all (.arr (.var rfl) (.var rfl))

theorem uu_kind : F1.HasKind [] UU .star := by
  exact .arr u_kind u_kind

theorem identity_u : F1.HasType [] [] Term.identity U :=
  F1.polymorphicIdentity

theorem identity_uu : F1.HasType [] [] Term.identity UU := by
  exact .lam u_kind (.var rfl u_kind)

theorem xx_contractum_typed :
    F1.HasType [] [] (Subject.inst xx Term.identity) U := by
  change F1.HasType [] [] (.app Term.identity Term.identity) U
  exact .app identity_uu identity_u

theorem xx_count : BareIdentity.count 0 xx = 1 := by
  simp [xx, BareIdentity.count]

example : BareIdentity.count 0 xxLam = 1 := by
  simp [xxLam, BareIdentity.count]

example : BareIdentity.count 0 mixed = 1 := by
  simp [mixed, BareIdentity.count]

example : BareIdentity.count 0 nestedCalls = 0 := by
  simp [nestedCalls, BareIdentity.count]

theorem xx_exact_iff :
    F1.HasType [] [] (.app (.lam xx) Term.identity) U ↔
      ∃ xs, CriticalDemands.Reads 0 xx Term.identity [] [] U xs ∧
        CriticalAlignment.ClosedCommon Term.identity
          (BareIdentity.bareRequests 0 xx xs) := by
  exact BareIdentity.exact_iff (b := xx) (d := []) (n := 0) (vs := [])
    (t := U) trivial

theorem xx_source_typed :
    F1.HasType [] [] (.app (.lam xx) Term.identity) U := by
  exact BareIdentity.restore (b := xx) (n := 0) (vs := []) (t := U)
    trivial (by simp [xx_count]) xx_contractum_typed

theorem xx_exact_forward :
    ∃ xs, CriticalDemands.Reads 0 xx Term.identity [] [] U xs ∧
      CriticalAlignment.ClosedCommon Term.identity
        (BareIdentity.bareRequests 0 xx xs) :=
  xx_exact_iff.mp xx_source_typed

theorem xx_exact_backward :
    (∃ xs, CriticalDemands.Reads 0 xx Term.identity [] [] U xs ∧
      CriticalAlignment.ClosedCommon Term.identity
        (BareIdentity.bareRequests 0 xx xs)) →
      F1.HasType [] [] (.app (.lam xx) Term.identity) U :=
  xx_exact_iff.mpr

example : BareIdentity.bareRequests 0 xx [UU, U] = [U] := by
  rfl

example : BareIdentity.bareRequests 0 mixed [U, UU] = [U] := by
  rfl

theorem xx_requests_retain_one :
    ∃ xs, CriticalDemands.Reads 0 xx Term.identity [] [] U xs ∧
      (BareIdentity.bareRequests 0 xx xs).length = 1 := by
  obtain ⟨xs, read⟩ := CriticalDemands.requests_of_reduct
    (n := 0) (b := xx) (u := Term.identity) (d := []) (vs := []) (t := U)
    (by simpa [Splice.apps] using xx_contractum_typed)
  have marked := BareIdentity.requests read trivial
  exact ⟨xs, read, by simpa [xx_count] using marked.1⟩

example : F1.HasType [] [] (.app (.lam xx) Term.identity) U :=
  xx_exact_backward xx_exact_forward

theorem xxLam_contractum_typed_with_trailing_argument :
    F1.HasType [] []
      (Splice.apps (Subject.inst xxLam Term.identity) [Term.identity]) U := by
  have inner : F1.HasType [] [U]
      (.app Term.identity Term.identity) U :=
    .app (SubjectPreservation.typing_weaken_head identity_uu U)
      (SubjectPreservation.typing_weaken_head identity_u U)
  have head : F1.HasType [] [] (.lam (.app Term.identity Term.identity))
      (.arr U U) := .lam u_kind inner
  have lift_identity :
      Subject.lift (Subject.one Term.identity) 1 = Term.identity := by
    rfl
  change F1.HasType [] []
    (.app (.lam (.app (Subject.lift (Subject.one Term.identity) 1)
      (Subject.lift (Subject.one Term.identity) 1))) Term.identity) U
  rw [lift_identity]
  exact F1.HasType.app head identity_u

theorem xxLam_source_typed_with_trailing_argument :
    F1.HasType [] []
      (Splice.apps (.app (.lam xxLam) Term.identity) [Term.identity]) U :=
  BareIdentity.restore (b := xxLam) (n := 0) (vs := [Term.identity]) (t := U)
    trivial (by simp [xxLam, BareIdentity.count])
    xxLam_contractum_typed_with_trailing_argument

theorem xxLam_exact_iff_with_trailing_argument :
    F1.HasType [] []
        (Splice.apps (.app (.lam xxLam) Term.identity) [Term.identity]) U ↔
      ∃ xs, CriticalDemands.Reads 0 xxLam Term.identity [] [Term.identity] U xs ∧
        CriticalAlignment.ClosedCommon Term.identity
          (BareIdentity.bareRequests 0 xxLam xs) :=
  BareIdentity.exact_iff (b := xxLam) (d := []) (n := 0)
    (vs := [Term.identity]) (t := U) trivial

example : ∃ xs, CriticalDemands.Reads 0 xxLam Term.identity [] [Term.identity] U xs ∧
    CriticalAlignment.ClosedCommon Term.identity (BareIdentity.bareRequests 0 xxLam xs) :=
  xxLam_exact_iff_with_trailing_argument.mp xxLam_source_typed_with_trailing_argument

-- Two bare copies remain distinct entries under both lambdas.
example : BareIdentity.bareRequests 0 (.lam (.lam (.app (.app (.var 3) (.var 2)) (.var 2)))) [U, UU] =
    [U, UU] := rfl

end TLCA12Q129ReviewClient
