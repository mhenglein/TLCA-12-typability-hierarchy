import FrontierResearch.Lowering.UniformArrowOperand
import FrontierResearch.Lowering.HeadResultPath

/-! Repeated calls need only one sustainable input type. Intermediate
results can be chosen at that input and the last result can be chosen freely. -/
namespace FrontierResearch.Lowering.FixedCallDomain
open Problem5 Problem5.Omega Subject SubjectPreservation CriticalDemands F1.Q010

/-- Quantify just the result. The domain can mention the surrounding kind variables. -/
def scheme (a : Ty) : Ty := .all .star (.arr (a.rename Nat.succ) (.var 0))

/-- Any actual arrow domain of this lambda can be kept. Follow the body to
an outer free variable, with the original input still bound at that domain,
and quantify only the new result. -/
theorem from_body (path : HeadResultPath.FreePath 1 b)
    (source : F1.HasType [] (context n) (.lam b) (.arr a s)) :
    F1.HasType [] (context n) (.lam b) (scheme a) := by
  have raised := CriticalHead.empty_to_kinds (d := [.star]) source
  obtain ⟨p,q,body,domain,_⟩ := F1Abstraction.arrow_view raised
  have result : F1.HasKind [.star] (.var 0) .star := .var rfl
  have restored : F1.HasType [.star] (p :: context n) b (.var 0) :=
    HeadResultPath.FreePath.retype (pre := [p]) path body result
  have adapted : F1.HasType [.star] (context n) (.lam b) (.arr a (.var 0)) :=
    .conv (.lam (F1.conv_wellKinded domain).2 restored)
      (F1.Conv.arr domain.sym (.refl result)) (.arr (F1.conv_wellKinded domain).1 result)
  have ka : F1.HasKind [] a .star := by cases F1.Boundary.typing_is_proper source; assumption
  have same : a.rename Nat.succ = a := by
    rw [← ConversionNormal.substVarRename, Shared.closed_sub ka]
  apply F1.HasType.gen
  simpa only [context, List.map_replicate, FreeHeadLowering.bottom, Ty.rename, upRen, same] using adapted

theorem at_result (h : F1.HasType d g f (scheme a)) (kb : F1.HasKind d b .star) :
    F1.HasType d g f (.arr a b) := by
  have use := F1.HasType.inst h kb
  change F1.HasType d g f (.arr (instantiate (a.rename Nat.succ) b) b) at use
  have same : instantiate (a.rename Nat.succ) b = a := StateTransition.drop_rename a b
  simpa only [same] using use

private theorem iter (fType : F1.HasType d g f (scheme a)) (seed : F1.HasType d g z a)
    (k : Nat) (kt : F1.HasKind d t .star) : F1.HasType d g (iterTerm f z (k+1)) t := by
  induction k generalizing t with
  | zero => exact .app (at_result fType kt) seed
  | succ _ ih => exact .app (at_result fType kt) (ih (F1.Boundary.typing_is_proper seed))

/-- Keep the outer β-redex and one declaration for x in x (… (x z)).
Use it a positive number of times, with any final type. -/
theorem shared (fType : F1.HasType d g u (scheme a)) (seed : F1.HasType d g z a)
    (k : Nat) (kt : F1.HasKind d t .star) :
    F1.HasType d g (.app (.lam (iterTerm (.var 0) (rename Nat.succ z) (k+1))) u) t := by
  have ks := F1.Boundary.typing_is_proper fType
  exact .app (.lam ks (iter (.var rfl ks) (typing_weaken_head seed (scheme a)) k kt)) fType

end FrontierResearch.Lowering.FixedCallDomain
