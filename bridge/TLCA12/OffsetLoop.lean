import TLCA12.OffsetFan
import TLCA12
import FrontierResearch.Lowering.HeadNormalization

namespace TLCA12.Offset.Fan
open FomegaCollapse

variable {r : Nat}

/-- The original head normalization result also excludes the loop
in the intrinsic rules, via Peng's closed collapse and readback. -/
theorem noLoop {K : List Kind} {T : Con K .star} :
    ¬ Ranked r [] (.ap delta delta) T := by
  intro h
  obtain ⟨_,typed⟩ := closed_collapse h.omega
  have out := lowerRanked (typed.toRanked Target.singletonNames)
  apply FrontierResearch.Lowering.HeadNormalization.loop_not_typable
  exact ⟨[.star],[],_,⟨FrontierResearch.Problem5.F1.firstKind_star,trivial⟩,
    by simp,out⟩

end TLCA12.Offset.Fan
