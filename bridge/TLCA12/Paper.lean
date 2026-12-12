import TLCA12.Controls
import TLCA12.Boundary

/-! Small, direct typings for the worked examples in the companion paper.
Both checks concern the unreduced Curry terms. -/
namespace TLCA12.Paper
open FrontierResearch.Problem5 FrontierResearch.Problem5.Omega
open FrontierResearch.Lowering.ConversionReflection (reflect_conv)

-- Page 1. A and B are different free ground variables.
private abbrev bin := Kind.arr .star (.arr .star .star)
private abbrev ab : List Kind := [.star, .star]
private abbrev cAB := Ty.app (.app (.var 0) (.var 1)) (.var 2)
private abbrev shared := Ty.all bin (.arr cAB cAB)
private abbrev left := Ty.abs .star (.abs .star (.var 1))
private abbrev right := Ty.abs .star (.abs .star (.var 0))

theorem projections :
    F1.HasType ab [] Term.identity shared ∧
    F1.HasType ab [shared] (.var 0) (.arr (.var 0) (.var 0)) ∧
    F1.HasType ab [shared] (.var 0) (.arr (.var 1) (.var 1)) := by
  have hk : F1.HasKind (bin :: ab) cAB .star := .app (.app (.var rfl) (.var rfl)) (.var rfl)
  have x : F1.HasType ab [shared] (.var 0) shared := .var rfl (.all (.arr hk hk))
  have specialize {p a} (hp : F1.HasKind ab p bin) (ha : F1.HasKind ab a .star)
      (e : Conv (instantiate cAB p) a) :
      F1.HasType ab [shared] (.var 0) (.arr a a) := by
    have h := F1.HasType.inst x hp
    exact .conv h (reflect_conv (F1.Boundary.typing_is_proper h) (.arr ha ha) (.arr e e))
      (.arr ha ha)
  exact ⟨.gen (.lam hk (.var rfl hk)),
    specialize (p := left) (.abs (.abs (.var rfl))) (.var rfl) (.trans (.app .beta .refl) .beta),
    specialize (p := right) (.abs (.abs (.var rfl))) (.var rfl) (.trans (.app .beta .refl) .beta)⟩

-- Page 2. One ordinary universal suffices after the observer has been fixed.
private abbrev U := Ty.all .star (.arr (.var 0) (.var 0))
private abbrev V := Ty.arr U U
private abbrev F (x : Ty) := Ty.arr U (.arr V x)
private abbrev R (x : Ty) := Ty.arr (F x) (F x)
private abbrev P := Ty.all .star (R (.var 0))
private abbrev receiver := Ty.arr (R U) (.arr (R V) U)
private abbrev supplier := Term.lam (.lam (.app (.var 1) (.var 0)))
private abbrev body := Term.lam (.app (.app (.var 0) (.var 1)) (.var 1))

private theorem unitKind {d} : F1.HasKind d U .star :=
  .all (.arr (.var rfl) (.var rfl))

private theorem funKind {d x} (h : F1.HasKind d x .star) : F1.HasKind d (F x) .star :=
  .arr unitKind (.arr (.arr unitKind unitKind) h)

theorem client :
    F1.HasType [] [] supplier P ∧
    F1.HasType [] [P] body (.arr receiver U) ∧
    F1.HasType [] [] (.app (.lam body) supplier) (.arr receiver U) := by
  have u : F1.HasKind [] U .star := unitKind
  have v := F1.HasKind.arr u u
  have f : F1.HasKind [.star] (F (.var 0)) .star := funKind (.var rfl)
  have p : F1.HasKind [] P .star := .all (.arr f f)
  have e : F1.HasType [] [] supplier P :=
    .gen (.lam f (.lam unitKind (.app (.var rfl f) (.var rfl unitKind))))
  have kr : F1.HasKind [] receiver .star :=
    .arr (.arr (funKind u) (funKind u)) (.arr (.arr (funKind v) (funKind v)) u)
  have call : F1.HasType [] [receiver, P] (.var 1) P := .var rfl p
  have k : F1.HasType [] [receiver, P] (.var 0) receiver := .var rfl kr
  have use : F1.HasType [] [P] body (.arr receiver U) :=
    .lam kr (.app (.app k (.inst call u)) (.inst call v))
  exact ⟨e, use, .app (.lam p use) e⟩

end TLCA12.Paper
