import FrontierResearch.Lowering.BottomCounterexample
import FrontierResearch.Lowering.UniversalRequests

/-! The same raw program that refutes bottom typing nevertheless types
at the universal arrow. One unary constructor connects its two calls. -/
namespace FrontierResearch.Lowering.GuardScheme
open Problem5 Problem5.Omega CallDichotomy BottomCounterexample FreeHeadLowering
open CriticalDemands UniformArrowOperand

private abbrev unary := Kind.arr .star .star
private abbrev family := Ty.all .star (.arr (.var 0) (.app (.var 1) (.var 0)))

/-- ∀R. (∀X. X → R X) → (∀X. X → R X), with R of kind ★ → ★. -/
def declaration : Ty := .all unary (.arr family family)

private theorem kf : F1.HasKind (unary :: d) family .star :=
  .all (.arr (.var rfl) (.app (.var rfl) (.var rfl)))

private theorem kd : F1.HasKind d declaration .star := .all (.arr kf kf)

theorem supplier : F1.HasType d g guard declaration := by
  apply F1.HasType.gen
  have x : F1.HasType (unary :: d) (family :: g.map (Ty.rename Nat.succ)) (.var 0) family :=
    .var rfl kf
  have xx := F1.HasType.app (.inst x kf) x
  exact .lam kf (.app (.lam (F1.Boundary.typing_is_proper xx) (.var rfl kf)) xx)

private abbrev kinds : List Kind := [.star,.star]
private abbrev env := [declaration,bottom]
private abbrev constB := Ty.all .star (.arr (.var 0) (.var 1))

private theorem at_identity : F1.HasType kinds env (.var 0) (.arr U U) := by
  have u : F1.HasKind kinds U .star := .all (.arr (.var rfl) (.var rfl))
  have cv : F1.Conv kinds .star
      (.all .star (.arr (.var 0) (.app (.abs .star (.var 0)) (.var 0)))) U :=
    .all (.arr (.refl (.var rfl)) (.beta (.var rfl) (.var rfl) (.var rfl)))
  have f : F1.HasType kinds env (.var 0) declaration := .var rfl kd
  exact .conv (.inst f (.abs (b := .var 0) (.var rfl))) (.arr cv cv) (.arr u u)

private theorem kc : F1.HasKind kinds constB .star := .all (.arr (.var rfl) (.var rfl))

private theorem at_constant : F1.HasType kinds env (.var 0) (.arr constB constB) := by
  have cv : F1.Conv kinds .star
      (.all .star (.arr (.var 0) (.app (.abs .star (.var 2)) (.var 0)))) constB :=
    .all (.arr (.refl (.var rfl)) (.beta (.var rfl) (.var rfl) (.var rfl)))
  have f : F1.HasType kinds env (.var 0) declaration := .var rfl kd
  exact .conv (.inst f (.abs (b := .var 1) (.var rfl))) (.arr cv cv) (.arr kc kc)

/-- The inner call chooses R X = X. The outer call chooses R X = B,
then specializes its result at A. Both lookups start at declaration. -/
theorem universal : F1.HasType [] [bottom] program scheme := by
  have u : F1.HasKind kinds U .star := .all (.arr (.var rfl) (.var rfl))
  have idU : F1.HasType kinds env Term.identity U :=
    .gen (.lam (.var rfl) (.var rfl (.var rfl)))
  have z : F1.HasType kinds env (.var 1) bottom := .var rfl (.all (.var rfl))
  have middle := F1.HasType.app (.inst z (.arr u kc)) (.app at_identity idU)
  have body : F1.HasType kinds env client (.arr (.var 1) (.var 0)) :=
    .inst (.app at_constant middle) (.var (i := 1) rfl)
  exact .gen (.gen (.app (.lam kd body) supplier))

/-- This describes all result types in the one-name uniform context. -/
theorem exact_types : F1.HasType [] [bottom] program t ↔ Serves scheme t :=
  ⟨fun h => UniversalRequests.covered h (fun bot => no_bottom ⟨1,bot⟩),
   fun use => CallCompatibleIdentity.use_at use universal⟩

theorem never_critical :
    ¬ CriticalHead.Critical (Splice.apps (.app (.lam b) program) vs) :=
  fun bad => UniversalRequests.critical (n := 1) bad universal

end FrontierResearch.Lowering.GuardScheme
