import TLCA12.Paper
import TLCA12.Consequences
import FrontierResearch.Lowering.FiniteMixedClients

/-! The last identity from page 3. Independent evidence for the failing
prefix choice and the repaired typing of the very same application. -/
namespace TLCA12.Paper
open FrontierResearch.Problem5 FrontierResearch.Problem5.Omega
open FrontierResearch.Lowering
open ObserverVariable (K W)
open LiveLast (I)
open LiveCollapse (D)
open LiveComponents (B)

private abbrev v := LiveLast.head I K
private abbrev bot := Ty.all .star (.var 0)

/-- Choose t : D from the start, then specialize t K at D and Q. -/
theorem repaired : F1.HasType [] [] v B := by
  let d := [Kind.star]
  let g := [D, D, Ty.var 0]
  let Q := Ty.arr (.arr (.var 0) (.arr D D)) D
  have w := F1.Boundary.typing_is_proper (IdentityOperator.k_first d [])
  have kd := F1.HasKind.arr w w
  have arg : F1.HasKind d (.arr (.var 0) (.arr D D)) .star :=
    .arr (.var rfl) (.arr kd kd)
  have pair : F1.HasType d g (LiveLast.pair (.var 2) (.var 1)) Q :=
    .lam arg (.app (.app (.var rfl arg) (.var (i := 3) rfl (.var rfl))) (.var (i := 2) rfl kd))
  have k := IdentityOperator.k_first d g
  have i : F1.HasType d g I D := .lam w (.var rfl w)
  have select : F1.HasType d g (.app (.var 0) K) W := .app (.var rfl kd) k
  have use : F1.HasType d g (.app (.var 0) K) (.arr D (.arr Q D)) :=
    .inst (.inst select kd) (.arr arg kd)
  exact .gen (.lam (.var rfl) (.lam kd (.lam kd (.app (.app (.app use i) pair) k))))

theorem finalIdentity :
    LiveLast.Test v ∧
    F1.HasType [] [] (.app (.app v v) I) (.arr bot bot) ∧
    ¬ F1.HasType [] [] I bot ∧
    F1.HasType [] [] (.app (.app (.app v v) I) I) W := by
  have k := IdentityOperator.k_first [] []
  have w := F1.Boundary.typing_is_proper k
  have i : F1.HasType [] [] I (.arr W W) := .lam w (.var rfl w)
  have test : LiveLast.Test v :=
    LiveLast.witness rfl rfl (F1.Embedding.hasType_embed i)
  have prefixInfo := LiveLast.boundary test
  refine ⟨test, prefixInfo.2.1, prefixInfo.2.2.2.2, ?_⟩
  have fn : F1.HasType [] [] v (.arr B (.arr D (.arr D W))) :=
    .inst repaired (F1.Boundary.typing_is_proper repaired)
  exact .app (.app (.app fn repaired) i) i

end TLCA12.Paper
