import FrontierResearch.Lowering.IdentitySourceSchemas
import FrontierResearch.Lowering.SharedLookupExamples

/-! A high constructor sends a binary Y either to itself or to its transpose.
The shared source has one high outer quantifier. The two observed ground
arrows differ even though their common argument is inhabited. -/
namespace FrontierResearch.Lowering.DependentFamilyExamples

open Problem5 Problem5.Omega ConversionKeys DependentExtraction

private abbrev binary := Kind.arr .star (.arr .star .star)
private abbrev high := Kind.arr binary binary
private abbrev U := Rigid.unitTy
private abbrev V := Ty.arr U U
private abbrev pair (a b : Ty) := Ty.app (.app (.var 0) a) b
private abbrev endo (a : Ty) := Ty.arr a a
private abbrev row := endo (pair U V)
private abbrev dom := Ty.all binary row
private abbrev applyF := Ty.app (.var 1) (.var 0)
private abbrev scheme := Ty.all high (request binary binary row applyF)
private abbrev leftT := Ty.arr dom (.all binary row)
private abbrev rightT := Ty.arr dom (.all binary (endo (pair V U)))

private theorem ku : F1.HasKind d U .star := .all (.arr (.var rfl) (.var rfl))
private theorem kv : F1.HasKind d V .star := .arr ku ku
private theorem pair_kind (ha : F1.HasKind (binary :: d) a .star)
    (hb : F1.HasKind (binary :: d) b .star) :
    F1.HasKind (binary :: d) (pair a b) .star := .app (.app (.var rfl) ha) hb
private theorem row_kind : F1.HasKind (binary :: d) row .star :=
  .arr (pair_kind ku kv) (pair_kind ku kv)
private theorem lkind : F1.HasKind [] leftT .star := .arr (.all row_kind) (.all row_kind)
private theorem rkind : F1.HasKind [] rightT .star :=
  .arr (.all row_kind) (.all (.arr (pair_kind kv ku) (pair_kind kv ku)))

private theorem kw : HasKind [binary, high] applyF binary := .app (.var rfl) (.var rfl)

private theorem recover_scheme : HasType [] [source binary binary] (.var 0) scheme :=
  IdentitySourceSchemas.recover (ks := [high]) (F1.Embedding.hasKind_embed row_kind) kw

private theorem supplier : HasType [] [] Term.identity scheme := by
  apply HasType.gen
  apply HasType.lam (F1.Embedding.hasKind_embed (.all row_kind))
  apply HasType.gen
  exact .inst (.var rfl (F1.Embedding.hasKind_embed (.all row_kind))) kw

private theorem uses : HasType [] [scheme] (.var 0) leftT ∧ HasType [] [scheme] (.var 0) rightT := by
  let base := HasType.var (i := 0) (g := [scheme]) rfl (LocalKinding.proper supplier)
  have same : HasKind [] (.abs binary (.var 0)) high := .abs (.var rfl)
  have swap : HasKind [] (.abs binary (.abs .star (.abs .star
    (.app (.app (.var 2) (.var 0)) (.var 1))))) high := .abs (.abs (.abs (.app (.app (.var rfl) (.var rfl)) (.var rfl))))
  exact ⟨.conv (.inst base same) (passes_conv 2 _) (F1.Embedding.hasKind_embed lkind),
    .conv (.inst base swap) (passes_conv 4 _) (F1.Embedding.hasKind_embed rkind)⟩

/-- Both closed demands come from one source for I. The function argument
is inhabited by I, and neither closed demand can serve the other. -/
theorem two_binary_demands :
    HasType [] [] Term.identity scheme ∧ HasType [] [source binary binary] (.var 0) scheme ∧
    HasType [] [scheme] (.var 0) leftT ∧ HasType [] [scheme] (.var 0) rightT ∧
    F1.HasType [] [] Term.identity dom ∧
    (¬ HasType [] [leftT] (.var 0) rightT) ∧ (¬ HasType [] [rightT] (.var 0) leftT) := by
  have diff : ¬ Conv leftT rightT := fun eq => (by decide : leftT ≠ rightT)
    (ObserverPairs.same_normal ((isNormal_iff _).1 (by decide)) ((isNormal_iff _).1 (by decide)) eq)
  exact ⟨supplier, recover_scheme, uses.1, uses.2, .gen (.lam (pair_kind ku kv) (.var rfl (pair_kind ku kv))),
    fun h => diff (SharedLookupExamples.arrow_lookup h), fun h => diff (SharedLookupExamples.arrow_lookup h).sym⟩

end FrontierResearch.Lowering.DependentFamilyExamples
