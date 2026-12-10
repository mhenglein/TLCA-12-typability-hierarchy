import FrontierResearch.Lowering.QuantifiedExamples
import FrontierResearch.Lowering.SharedLookupExamples

/-! A result-side quantifier supplies a live argument to an order-two
constructor. Two distinct computations at that argument share one F₁ type. -/
namespace FrontierResearch.Lowering.ResultDependentExamples

open Problem5 Problem5.Omega ConversionKeys
private abbrev κ := Rigid.unary
private abbrev jk := Kind.arr κ κ
private abbrev hk := Kind.arr κ .star
private abbrev binary := Kind.arr .star κ
private abbrev U := Rigid.unitTy
private abbrev endo (t : Ty) := Ty.arr t t
private abbrev A := Ty.all jk (.all hk (.arr (.all κ (.app (.var 1) (.var 0)))
  (.all κ (.app (.var 1) (.app (.var 2) (.var 0))))))

private abbrev gU := Ty.app (.var 0) U
private abbrev ggU := Ty.app (.var 0) gU
private abbrev D := Ty.all κ (endo gU)
private abbrev leftT := Ty.arr D (.all κ (endo gU))
private abbrev rightT := Ty.arr D (.all κ (endo ggU))
private abbrev chosen := Ty.app (.app (.var 1) gU) ggU
private abbrev P := Ty.all binary (.arr D (.all κ (endo chosen)))
private abbrev once := Ty.abs κ (.var 0)
private abbrev twice := Ty.abs κ (.abs .star (.app (.var 1) (.app (.var 1) (.var 0))))
private abbrev observe := Ty.abs κ (endo gU)
private abbrev pick (j : Nat) := Ty.abs .star (.abs .star (.var j))

private theorem ku : F1.HasKind d U .star := .all (.arr (.var rfl) (.var rfl))
private theorem kg : F1.HasKind (κ :: d) gU .star := .app (.var rfl) ku
private theorem kgg : F1.HasKind (κ :: d) ggU .star := .app (.var rfl) kg
private theorem kd : F1.HasKind d D .star := .all (.arr kg kg)
private theorem kl : F1.HasKind [] leftT .star := .arr kd (.all (.arr kg kg))
private theorem kr : F1.HasKind [] rightT .star := .arr kd (.all (.arr kgg kgg))

private theorem source_id : HasType [] [] Term.identity A := by
  have dom : HasKind [hk,jk] (.all κ (.app (.var 1) (.var 0))) .star := .all (.app (.var rfl) (.var rfl))
  apply HasType.gen
  apply HasType.gen
  apply HasType.lam dom
  apply HasType.gen
  have karg : HasKind [κ,hk,jk] (.all κ (.app (.var 2) (.var 0))) .star := .all (.app (.var rfl) (.var rfl))
  exact .inst (.var rfl karg)
    (show HasKind [κ,hk,jk] (.app (.var 2) (.var 0)) κ from .app (.var rfl) (.var rfl))

private theorem source_requests : HasType [] [A] (.var 0) leftT ∧ HasType [] [A] (.var 0) rightT := by
  have base := HasType.var (i := 0) (g := [A]) rfl (LocalKinding.proper source_id)
  have ko : HasKind [] observe hk := .abs (F1.Embedding.hasKind_embed (.arr kg kg))
  have k1 : HasKind [] once jk := .abs (.var rfl)
  have k2 : HasKind [] twice jk := .abs (.abs (.app (.var rfl) (.app (.var rfl) (.var rfl))))
  exact ⟨.conv (.inst (.inst base k1) ko) (passes_conv 2 _) (F1.Embedding.hasKind_embed kl),
    .conv (.inst (.inst base k2) ko) (passes_conv 3 _) (F1.Embedding.hasKind_embed kr)⟩

private theorem target_id : F1.HasType [] [] Term.identity P := by
  let arg := Ty.abs .star (.app (.app (.var 2) (.app (.var 1) (.var 0)))
    (.app (.var 1) (.app (.var 1) (.var 0))))
  have ki : F1.HasKind [κ,binary] arg κ :=
    .abs (.app (.app (.var rfl) (.app (.var rfl) (.var rfl))) (.app (.var rfl) (.app (.var rfl) (.var rfl))))
  have kc : F1.HasKind [κ,binary] chosen .star := .app (.app (.var rfl) kg) kgg
  apply F1.HasType.gen
  apply F1.HasType.lam kd
  apply F1.HasType.gen
  have use := F1.HasType.inst (F1.HasType.var (g := [D]) (i := 0) rfl kd) ki
  exact .conv use (ConversionReflection.reflect_conv (F1.Boundary.typing_is_proper use)
    (.arr kc kc) (passes_conv 1 _)) (.arr kc kc)

/-- The common source uses J = λF.F and J = λF.λX.F(F X). The result
binder F remains free in its body on both sides of the comparison. Its
argument domain is inhabited. Neither requested arrow can serve the other. -/
theorem two_live_calls :
    HasType [] [] Term.identity A ∧ HasType [] [A] (.var 0) leftT ∧ HasType [] [A] (.var 0) rightT ∧
    F1.HasType [] [] Term.identity D ∧ F1.HasType [] [] Term.identity P ∧
    F1.HasType [] [P] (.var 0) leftT ∧ F1.HasType [] [P] (.var 0) rightT ∧
    (¬ HasType [] [leftT] (.var 0) rightT) ∧ (¬ HasType [] [rightT] (.var 0) leftT) := by
  have base := F1.HasType.var (g := [P]) (i := 0) rfl (F1.Boundary.typing_is_proper target_id)
  have k1 : F1.HasKind [] (pick 1) binary := .abs (.abs (.var rfl))
  have k0 : F1.HasKind [] (pick 0) binary := .abs (.abs (.var rfl))
  have a := F1.HasType.inst base k1
  have b := F1.HasType.inst base k0
  have diff : ¬ Conv leftT rightT := fun eq => (by decide : leftT ≠ rightT)
    (ObserverPairs.same_normal ((isNormal_iff _).1 (by decide)) ((isNormal_iff _).1 (by decide)) eq)
  exact ⟨source_id, source_requests.1, source_requests.2, .gen (.lam kg (.var rfl kg)), target_id,
    .conv a (ConversionReflection.reflect_conv (F1.Boundary.typing_is_proper a) kl (passes_conv 2 _)) kl,
    .conv b (ConversionReflection.reflect_conv (F1.Boundary.typing_is_proper b) kr (passes_conv 2 _)) kr,
    fun h => diff (SharedLookupExamples.arrow_lookup h), fun h => diff (SharedLookupExamples.arrow_lookup h).sym⟩

end FrontierResearch.Lowering.ResultDependentExamples
