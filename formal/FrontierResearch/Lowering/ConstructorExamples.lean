import FrontierResearch.Lowering.ConstructorSource
import FrontierResearch.Lowering.IdentityClientTraces
import FrontierResearch.Lowering.AppliedIdentityBoundary

/-! One order-two H is observed at two closed monomorphic constructors.
The quantified function observes its own constructor at three distinct
proper types. The result of the raw application depends on this choice. -/
namespace FrontierResearch.Lowering.ConstructorExamples

open Problem5 Problem5.Omega ConversionKeys DomainHeads OpenObservations

abbrev U := Rigid.unitTy
abbrev square (x : Ty) := Ty.arr x x
abbrev V := square U
abbrev W := square V
private abbrev idK := Ty.abs .star (.var 0)
private abbrev dupK := Ty.abs .star (square (.var 0))
private abbrev highValue := Ty.arr (.app (.var 0) idK) (.app (.var 0) dupK)
private abbrev gAt (x : Ty) := Ty.app (.var 0) x
private abbrev inputPattern := Ty.arr (gAt U) (gAt V)
private abbrev resultPattern := square (gAt W)
abbrev opType := Ty.all Rigid.unary (.arr inputPattern resultPattern)
private abbrev argument (z : Ty) := Ty.arr (.arr U z) (.arr V z)
private abbrev result (z : Ty) := square (.arr W z)
abbrev scheme := Ty.all Rigid.high (.arr opType (.arr (argument highValue) (result highValue)))
private abbrev valueAt (t : Ty) := Ty.arr t (square t)
abbrev demand (t : Ty) := Ty.arr opType (.arr (argument (valueAt t)) (result (valueAt t)))

private theorem ku : F1.HasKind d U .star := .all (.arr (.var rfl) (.var rfl))
private theorem kv : F1.HasKind d V .star := .arr ku ku
private theorem kw : F1.HasKind d W .star := .arr kv kv

private theorem kop : F1.HasKind d opType .star := by
  have kg : F1.HasKind (Rigid.unary :: d) (.var 0) Rigid.unary := .var rfl
  exact .all (.arr (.arr (.app kg ku) (.app kg kv)) (.arr (.app kg kw) (.app kg kw)))

private theorem ka (kz : F1.HasKind d z .star) : F1.HasKind d (argument z) .star :=
  .arr (.arr ku kz) (.arr kv kz)

theorem demand_kind (kt : F1.HasKind d t .star) : F1.HasKind d (demand t) .star := by
  let kz := F1.HasKind.arr kt (.arr kt kt)
  exact .arr kop (.arr (ka kz) (.arr (.arr kw kz) (.arr kw kz)))

/-- A genuine Fω derivation, with no factorization needed in the statement. -/
theorem source : HasType [] [] (F1.Q010.numeral 1) scheme := by
  let H := HasKind.var (i := 0) (d := [Rigid.high]) (k := Rigid.high) rfl
  have kz : HasKind [Rigid.high] highValue .star :=
    .arr (.app H (.abs (.var rfl))) (.app H (.abs (.arr (.var rfl) (.var rfl))))
  have kk : HasKind [Rigid.high] (.abs .star (.arr (.var 0) (highValue.rename Nat.succ))) Rigid.unary :=
    .abs (.arr (.var rfl) (ProducersSyntax.omega_rename kz (fun h => by simpa using h)))
  have input : HasKind [Rigid.high] (argument highValue) .star :=
    .arr (.arr (F1.Embedding.hasKind_embed ku) kz) (.arr (F1.Embedding.hasKind_embed kv) kz)
  have output : HasKind [Rigid.high] (result highValue) .star :=
    .arr (.arr (F1.Embedding.hasKind_embed kw) kz) (.arr (F1.Embedding.hasKind_embed kw) kz)
  apply HasType.gen
  apply HasType.lam (F1.Embedding.hasKind_embed kop)
  apply HasType.lam input
  have f := HasType.var (i := 1) (d := [Rigid.high]) (g := [argument highValue,opType])
    (a := opType) rfl (F1.Embedding.hasKind_embed kop)
  exact .app (.conv (.inst f kk) (.arr (.arr .beta .beta) (.arr .beta .beta)) (.arr input output))
    (.var (i := 0) rfl input)

private abbrev observer (t : Ty) := Ty.abs Rigid.unary (.app (.var 0) t)

/-- Specializing H to application at t gives an exact request. -/
theorem caller (kt : F1.HasKind [] t .star) : HasType [] [scheme] (.var 0) (demand t) := by
  have kh : HasKind [] (observer t) Rigid.high :=
    .abs (.app (.var rfl) (F1.Embedding.hasKind_embed (Shared.closed_kind kt)))
  have ev (g : Ty) : Conv (.app (observer t) g) (.app g t) := by
    have cv : Conv (.app (observer t) g) (instantiate (.app (.var 0) t) g) := .beta
    change Conv _ (.app g (instantiate t g)) at cv
    rwa [show instantiate t g = t from Shared.closed_sub kt _] at cv
  have z : Conv (.arr (.app (observer t) idK) (.app (observer t) dupK)) (valueAt t) :=
    .arr ((ev _).trans .beta) ((ev _).trans .beta)
  have cf := Conv.arr (Conv.arr (a := U) .refl z) (Conv.arr (a := V) .refl z)
  have cr := Conv.arr (Conv.arr (a := W) .refl z) (Conv.arr (a := W) .refl z)
  exact .conv (.inst (.var (i := 0) rfl (LocalKinding.proper source)) kh)
    (.arr .refl (.arr cf cr)) (F1.Embedding.hasKind_embed (demand_kind kt))

/-- The quantified function and both supplied inputs have closed inhabitants.
The complete requests are incomparable even under unrestricted variable lookup. -/
theorem inhabited_and_incomparable :
    F1.HasType [] [] (.lam Term.identity) opType ∧
    F1.HasType [] [] (.lam (.lam (.lam Term.identity))) (argument (valueAt U)) ∧
    F1.HasType [] [] (.lam (.lam (.lam Term.identity))) (argument (valueAt V)) ∧
    (¬ HasType [] [demand U] (.var 0) (demand V)) ∧
    (¬ HasType [] [demand V] (.var 0) (demand U)) := by
  have kg : F1.HasKind [Rigid.unary] (.var 0) Rigid.unary := .var rfl
  have fn : F1.HasType [] [] (.lam Term.identity) opType :=
    .gen (.lam (.arr (.app kg ku) (.app kg kv)) (.lam (.app kg kw) (.var rfl (.app kg kw))))
  have arg {t} (kt : F1.HasKind [] t .star) :
      F1.HasType [] [] (.lam (.lam (.lam Term.identity))) (argument (valueAt t)) :=
    .lam (.arr ku (.arr kt (.arr kt kt))) (.lam kv (.lam kt (.lam kt (.var rfl kt))))
  have different : ¬ Conv (demand U) (demand V) := fun cv =>
    (by decide : demand U ≠ demand V) (ObserverPairs.same_normal
      ((isNormal_iff _).1 (by decide)) ((isNormal_iff _).1 (by decide)) cv)
  exact ⟨fn,arg ku,arg kv,fun h => different (SharedLookupExamples.arrow_lookup h),
    fun h => different (SharedLookupExamples.arrow_lookup h).sym⟩

end FrontierResearch.Lowering.ConstructorExamples
