import FrontierResearch.Lowering.IdentitySourceSchemas
import FrontierResearch.Lowering.PointwiseChoice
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

/-- At functional kind, even the sole candidate may be a neutral variable.
Selecting it yields a beta-inequivalent eta expansion. -/
theorem neutral_selection :
    let chosen := PointwiseChoice.choose (n := 1) binary (GenericInterfaceSelectors.projection (0 : Fin 1))
      (fun _ => Ty.var 0)
    F1.HasKind [binary] chosen binary ∧ ¬ Conv chosen (.var 0) := by
  dsimp only
  refine ⟨PointwiseChoice.choose_kind (n := 1) binary _ _ (GenericInterfaceSelectors.projection_kind _)
    (fun _ => F1.HasKind.var (i := 0) rfl), ?_⟩
  let expanded := Ty.abs .star (.abs .star (.app (.app (.var 2) (.var 1)) (.var 0)))
  have expands : Conv (PointwiseChoice.choose (n := 1) binary (GenericInterfaceSelectors.projection (0 : Fin 1))
      (fun _ => Ty.var 0)) expanded := passes_conv 3 _
  intro cv
  have different : expanded ≠ Ty.var 0 := by decide
  exact different (ObserverPairs.same_normal ((isNormal_iff _).1 (by decide)) .var (expands.sym.trans cv))

/-- The first caller opens a proper X and observes G X U. The second opens
a binary Z and observes G (Z U U) V. Each keeps Y live in its own result. -/
private abbrev bodyX := endo (pair (.var 1) U)
private abbrev bodyZ := endo (pair (.app (.app (.var 1) U) U) V)
private abbrev transpose := Ty.abs .star (.abs .star (.app (.app (.var 2) (.var 0)) (.var 1)))
private abbrev prefixX := Ty.all .star (request binary binary bodyX (.var 0))
private abbrev prefixZ := Ty.all binary (request binary binary bodyZ transpose)

private theorem kx : F1.HasKind [binary, .star] bodyX .star := by
  have h := pair_kind (F1.HasKind.var (d := [binary,.star]) (i := 1) rfl) ku
  exact .arr h h
private theorem kz : F1.HasKind [binary, binary] bodyZ .star := by
  have h := pair_kind (F1.HasKind.app (.app (.var (i := 1) (d := [binary,binary]) rfl) ku) ku) kv
  exact .arr h h
private theorem ktp : F1.HasKind (binary :: d) transpose binary :=
  .abs (.abs (.app (.app (.var rfl) (.var rfl)) (.var rfl)))

private theorem mixed_source :
    HasType [] [source binary binary] (.var 0) prefixX ∧
    HasType [] [source binary binary] (.var 0) prefixZ :=
  ⟨IdentitySourceSchemas.recover (ks := [.star]) (F1.Embedding.hasKind_embed kx) (.var rfl),
   IdentitySourceSchemas.recover (ks := [binary]) (F1.Embedding.hasKind_embed kz)
     (F1.Embedding.hasKind_embed ktp)⟩

private def twoTypes (left right : Ty) (i : Fin 2) := if i.val = 0 then left else right

private theorem each {P : Ty → Prop} (left : P l) (right : P r) (i : Fin 2) :
    P (twoTypes l r i) := by
  unfold twoTypes
  split <;> assumption

/-- The generic one-input theorem supplies a common declaration for the
two binary calls. The proof obtains P from their actual source lookups. -/
theorem shared_binary_calls : ∃ p, F1.HasType [] [] Term.identity p ∧
    F1.HasType [] [p] (.var 0) leftT ∧ F1.HasType [] [p] (.var 0) rightT := by
  obtain ⟨p, prod, calls⟩ := IdentitySourceSchemas.direct_family
    (ks := [high]) (F1.Embedding.hasKind_embed row_kind) kw (twoTypes leftT rightT)
    (each (P := fun t => F1.HasKind [] t .star) lkind rkind)
    (each (P := fun t => HasType [] [scheme] (.var 0) t) uses.1 uses.2)
  exact ⟨p, prod, calls 0, calls 1⟩

/-- Both client prefixes contain a live variable, at different kinds. The
same declaration must support both resulting closed types for the same I. -/
theorem mixed_prefixes :
    HasType [] [source binary binary] (.var 0) prefixX ∧
    HasType [] [source binary binary] (.var 0) prefixZ ∧ ¬ Conv prefixX prefixZ ∧
    ∃ p, F1.HasType [] [] Term.identity p ∧
      F1.HasType [] [p] (.var 0) prefixX ∧ F1.HasType [] [p] (.var 0) prefixZ := by
  have firstX : F1.HasKind [] prefixX .star := .all (request_kind kx (.var rfl))
  have firstZ : F1.HasKind [] prefixZ .star := .all (request_kind kz ktp)
  obtain ⟨p, prod, calls⟩ := DependentFamilies.all_finite (twoTypes prefixX prefixZ)
    (each (P := fun t => F1.HasKind [] t .star) firstX firstZ)
    (each (P := fun t => HasType [] [source binary binary] (.var 0) t) mixed_source.1 mixed_source.2)
  have distinct : ¬ Conv prefixX prefixZ := by
    intro cv
    have mismatch : Kind.star = binary := (NormalInversion.all_parts cv).1
    cases mismatch
  exact ⟨mixed_source.1, mixed_source.2, distinct, p, prod, calls 0, calls 1⟩

end FrontierResearch.Lowering.DependentFamilyExamples
