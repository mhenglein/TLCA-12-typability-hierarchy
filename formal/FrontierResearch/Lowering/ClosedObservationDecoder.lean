import FrontierResearch.Lowering.UnaryProbe

/-! When can one closed type function recover G B from G A?
The proper observations are the actual applications of G at A and B. -/
namespace FrontierResearch.Lowering.ClosedObservationDecoder

open Problem5 Problem5.Omega UnaryProbe

/-- The same fixed D must work for this constructor G at these two inputs. -/
def Transfers (D A B G : Ty) : Prop := Conv (.app D (.app G A)) (.app G B)

private theorem id_beta (a : Ty) : Conv (.app idInput a) a := .beta
private theorem arrow_beta (a : Ty) : Conv (.app arrowInput a) (.arr a a) := .beta
private theorem id_kind : HasKind [] idInput Finite.unaryKind := .abs (.var rfl)

/-- If A and B agree, the identity transfers every observed value. -/
theorem transfer_identity (eq : Conv A B) (G : Ty) : Transfers idInput A B G :=
  (id_beta _).trans (.app .refl eq)

/-- To move observations to a universal test type, two closed monomorphic
constructors already force the two test types to be convertible. -/
theorem two_tests_iff :
    (∃ D, HasKind [] D Finite.unaryKind ∧
      Transfers D A (.all k b) idInput ∧ Transfers D A (.all k b) arrowInput) ↔
    Conv A (.all k b) := by
  constructor
  · rintro ⟨D, hd, first, second⟩
    have h₀ := first.trans (id_beta _)
    have h₁ := second.trans (arrow_beta _)
    have ident := mixed_outputs_identity hd h₀ h₁
    have keep : Conv (.app D (.app idInput A)) A :=
      (Conv.app ident .refl).trans ((id_beta _).trans (id_beta A))
    exact keep.sym.trans h₀
  · intro eq
    exact ⟨idInput, id_kind, transfer_identity eq _, transfer_identity eq _⟩

private abbrev U := Rigid.unitTy
private abbrev W := Ty.arr U U
private abbrev constU := Ty.abs .star U
private abbrev constW := Ty.abs .star W

/-- For all closed unary constructors, the two test points may be arbitrary.
The identity input reads A; two constant inputs force D to be the identity. -/
theorem all_closed_iff :
    (∃ D, HasKind [] D Finite.unaryKind ∧
      ∀ G, HasKind [] G Finite.unaryKind → Transfers D A B G) ↔ Conv A B := by
  constructor
  · rintro ⟨D, hd, law⟩
    have uKind : HasKind (.star :: []) U .star := .all (.arr (.var rfl) (.var rfl))
    have h₀ := (law constU (.abs uKind)).trans (show Conv (.app constU B) U from .beta)
    have h₁ := (law constW (.abs (.arr uKind uKind))).trans (show Conv (.app constW B) W from .beta)
    have ident := mixed_outputs_identity hd h₀ h₁
    have keep : Conv (.app D (.app idInput A)) A :=
      (Conv.app ident .refl).trans ((id_beta _).trans (id_beta A))
    exact keep.sym.trans ((law idInput id_kind).trans (id_beta B))
  · intro eq
    exact ⟨idInput, id_kind, fun G _ => transfer_identity eq G⟩

/-- Both test points in the negative instance have closed F₁ inhabitants. -/
def kestrelTy : Ty := .all .star (.arr (.var 0) (.arr (.var 0) (.var 0)))

theorem inhabited_test_points :
    F1.HasType [] [] Term.identity Rigid.unitTy ∧ F1.HasType [] [] Term.kestrel kestrelTy :=
  ⟨.gen (.lam (.var rfl) (.var rfl (.var rfl))),
   .gen (.lam (.var rfl) (.lam (.var rfl) (.var rfl (.var rfl))))⟩

theorem no_transfer_between_controls :
    ¬ ∃ D, HasKind [] D Finite.unaryKind ∧
      Transfers D Rigid.unitTy kestrelTy idInput ∧ Transfers D Rigid.unitTy kestrelTy arrowInput := by
  intro h
  have bad := two_tests_iff.mp h
  obtain ⟨z,l,r⟩ := ConversionCore.convJoin bad
  have hu := ConversionNormal.normalStarEq ((ConversionKeys.isNormal_iff U).mp rfl) l
  have hk := ConversionNormal.normalStarEq ((ConversionKeys.isNormal_iff kestrelTy).mp rfl) r
  have different : U ≠ kestrelTy := by decide
  exact different (hu.symm.trans hk)

/-- A fixed closed test loses injectivity as soon as closed polymorphic
constants are admitted: the identity and the constant U agree exactly at U. -/
theorem fixed_test_collision :
    F1.HasKind [] idInput Finite.unaryKind ∧ F1.HasKind [] (.abs .star Rigid.unitTy) Finite.unaryKind ∧
    Conv (.app idInput Rigid.unitTy) (.app (.abs .star Rigid.unitTy) Rigid.unitTy) ∧
    ¬ Conv idInput (.abs .star Rigid.unitTy) := by
  refine ⟨.abs (.var rfl), .abs (.all (.arr (.var rfl) (.var rfl))),
    (id_beta U).trans (show Conv (.app constU U) U from .beta).sym, ?_⟩
  intro bad
  obtain ⟨z,l,r⟩ := ConversionCore.convJoin bad
  have hl := ConversionNormal.normalStarEq ((ConversionKeys.isNormal_iff idInput).mp rfl) l
  have hr := ConversionNormal.normalStarEq ((ConversionKeys.isNormal_iff constU).mp rfl) r
  have different : idInput ≠ constU := by decide
  exact different (hl.symm.trans hr)

end FrontierResearch.Lowering.ClosedObservationDecoder
