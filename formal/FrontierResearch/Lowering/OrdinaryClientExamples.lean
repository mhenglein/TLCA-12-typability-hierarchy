import FrontierResearch.Lowering.OrdinaryClient

/-! The same marked term variable can be used at two distinct higher-order
functions under a live ordinary type binder. Both raw lookups index one entry. -/
namespace FrontierResearch.Lowering.OrdinaryClientExamples

open Problem5 Problem5.Omega Shared OmegaTrace OrdinaryClient

private abbrev input := Conversion.identity
private abbrev p := functionPattern
private abbrev s := highScheme input p
private abbrev x := Ty.var 0
private abbrev xx := Ty.arr x x
private abbrev v := Rigid.unitTy
private abbrev termBody := Term.lam (.app (.app (.var 1) (.var 1)) (.var 0))
def subject : Term := .lam termBody

private theorem sk : HasKind d s .star :=
  .all (.arr (.app (.var rfl) (.abs (.var rfl))) (.app (.var rfl) (.abs (.var rfl))))

/-- Pick λg.X and λg.(X → X) in the same ordinary type context X:★.
They give the two lookups types X → X and (X → X) → (X → X). -/
private def inside : Trace [.star] [x,s] (.app (.app (.var 1) (.var 1)) (.var 0)) x := by
  have h : HasKind [.star] x .star := .var rfl
  have v1 : Trace [.star] [x,s] (.var 1) s := .var rfl sk
  have f : HasKind [.star] (.abs Rigid.unary (.var 1)) Rigid.high := .abs (.var rfl)
  have g : HasKind [.star] (.abs Rigid.unary (.arr (.var 1) (.var 1))) Rigid.high := .abs (.arr (.var rfl) (.var rfl))
  have arg : Trace [.star] [x,s] (.var 1) xx := .conv (.inst v1 f) (.arr .beta .beta) (.arr h h)
  have fn : Trace [.star] [x,s] (.var 1) (.arr xx xx) := .conv (.inst v1 g) (.arr .beta .beta) (.arr (.arr h h) (.arr h h))
  exact .app (.app fn arg) (.var rfl h)

private def body : Trace [] [s] termBody v := .gen (.lam (.var rfl) inside)

theorem repeated : HasType [] [] subject (.arr s v) ∧ F1.HasType [] [] subject (.arr v v) := by
  have matchesBody : Matches input p 0 body :=
    .gen (by decide) (.lam _ (by decide) (.app (.app
      (.use _ _ _ _ _ (by decide)) (.use _ _ _ _ _ (by decide))) (.var _ _ (by decide) (by decide))))
  exact ⟨(Trace.lam sk body).typing, close_shared (F1.Embedding.hasKind_embed Conversion.identity_kind) matchesBody⟩

end FrontierResearch.Lowering.OrdinaryClientExamples
