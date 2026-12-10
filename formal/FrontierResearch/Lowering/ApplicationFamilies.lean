import FrontierResearch.Lowering.ApplicationForm
import FrontierResearch.Lowering.FamilyContexts
import FrontierResearch.Lowering.VectorFamilies

/-! Finite sharing for the genuine application in Church numeral one.

The input of `f` is selected from the caller's `B` rows, while the result of
`f x` is selected independently from its `C` rows.  Both selections use the
same caller block and the same first-order selector. -/
namespace FrontierResearch.Lowering.ApplicationFamilies

open Problem5 Problem5.Omega ConversionCore ConversionNormal
open FiniteClients OpenObservations FamilyContexts QuantifiedClients
  GenericInterfaceSelectors BinderMaps
open SimultaneousInputs PointwiseChoice VectorFamilies
open ApplicationForm

private theorem shiftPast_nil (as : List Kind) (t : Ty) :
    shiftPast as [] t = t := by
  have lift_id : ∀ n, liftRenN n (fun j => j) = (fun j => j) := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      funext i
      cases i with
      | zero => rfl
      | succ i =>
        change (liftRenN n (fun j => j) i) + 1 = i + 1
        rw [ih]
  unfold shiftPast
  simp only [List.length_nil, Nat.zero_add]
  rw [lift_id]
  exact renameId t

/-! One common declaration serves all rows whose two quantified prefixes and
their first-order arguments are fixed.  The ambient first-order context may
vary with the row. -/
theorem join_rows (xs zs : List Kind)
    (xsFirst : F1.FirstContext xs) (zsFirst : F1.FirstContext zs)
    (ds : Fin n → List Kind) (b c : Fin n → Ty)
    (vs ws : Fin n → List Ty)
    (ctx : ∀ i, F1.FirstContext (ds i))
    (kb : ∀ i, F1.HasKind (xs ++ ds i) (b i) .star)
    (kc : ∀ i, F1.HasKind (zs ++ ds i) (c i) .star)
    (kv : ∀ i, FirstArguments (ds i) xs (vs i))
    (kw : ∀ i, FirstArguments (ds i) zs (ws i)) :
    ∃ p, F1.HasType [] [] (F1.Q010.numeral 1) p ∧
      ∀ i, F1.HasType [] [p] (.var 0)
        (quantify (ds i)
          (ApplicationForm.body xs zs (b i) (c i) (vs i) (ws i))) := by
  obtain ⟨big, firstBig, blocks⟩ := common_blocks ds ctx
  let block (i : Fin n) := Classical.choice (blocks i)
  let allKs := arrows n .star :: big

  /- The two calls below intentionally share `block`; with `rs = []`, both
  selectors are the same variable `.var 0` at `arrows n .star`. -/
  obtain ⟨bodyB, selectedV, bodyBKind, selectedVArgs, _bodyBResultKind,
      bodyBSelect, _bodyBResultSelect, bodyBResultSelectLifted⟩ :=
    VectorFamilies.select_rows xs [] xsFirst (by trivial) ds b vs ctx block kb kv
  obtain ⟨bodyC, selectedW, bodyCKind, selectedWArgs, _bodyCResultKind,
      bodyCSelect, _bodyCResultSelect, bodyCResultSelectLifted⟩ :=
    VectorFamilies.select_rows zs [] zsFirst (by trivial) ds c ws ctx block kc kw

  have bSubKind : F1.HasKind allKs
      (bodyB.subst (prefixSub selectedV)) .star := by
    apply F1.Boundary.kind_subst bodyBKind
    intro i k h hk
    exact first_valid selectedVArgs h hk
  have cSubKind : F1.HasKind allKs
      (bodyC.subst (prefixSub selectedW)) .star := by
    apply F1.Boundary.kind_subst bodyCKind
    intro i k h hk
    exact first_valid selectedWArgs h hk
  have fKind : F1.HasKind allKs
      (.arr (bodyB.subst (prefixSub selectedV)) (quantify zs bodyC)) .star :=
    .arr bSubKind (quant_kind zsFirst bodyCKind)
  have xKind : F1.HasKind allKs (quantify xs bodyB) .star :=
    quant_kind xsFirst bodyBKind
  have sharedKind : F1.HasKind allKs
      (ApplicationForm.body xs zs bodyB bodyC selectedV selectedW) .star := by
    dsimp [ApplicationForm.body]
    exact .arr (.arr bSubKind (quant_kind zsFirst bodyCKind))
      (.arr xKind cSubKind)

  have fVar : F1.HasType allKs
      [quantify xs bodyB,
        .arr (bodyB.subst (prefixSub selectedV)) (quantify zs bodyC)]
      (.var 1) (.arr (bodyB.subst (prefixSub selectedV)) (quantify zs bodyC)) :=
    .var (by simp) fKind
  have xVar : F1.HasType allKs
      [quantify xs bodyB,
        .arr (bodyB.subst (prefixSub selectedV)) (quantify zs bodyC)]
      (.var 0) (quantify xs bodyB) :=
    .var (by simp) xKind
  have xAtB : F1.HasType allKs
      [quantify xs bodyB,
        .arr (bodyB.subst (prefixSub selectedV)) (quantify zs bodyC)]
      (.var 0) (bodyB.subst (prefixSub selectedV)) :=
    specialize_prefix_dep xsFirst selectedVArgs bodyBKind xVar
  have applied : F1.HasType allKs
      [quantify xs bodyB,
        .arr (bodyB.subst (prefixSub selectedV)) (quantify zs bodyC)]
      (.app (.var 1) (.var 0)) (quantify zs bodyC) :=
    .app fVar xAtB
  have resultAtC : F1.HasType allKs
      [quantify xs bodyB,
        .arr (bodyB.subst (prefixSub selectedV)) (quantify zs bodyC)]
      (.app (.var 1) (.var 0)) (bodyC.subst (prefixSub selectedW)) :=
    specialize_prefix_dep zsFirst selectedWArgs bodyCKind applied
  have inner : F1.HasType allKs
      [.arr (bodyB.subst (prefixSub selectedV)) (quantify zs bodyC)]
      (.lam (.app (.var 1) (.var 0)))
      (.arr (quantify xs bodyB) (bodyC.subst (prefixSub selectedW))) :=
    .lam xKind resultAtC
  have prod : F1.HasType allKs [] (F1.Q010.numeral 1)
      (ApplicationForm.body xs zs bodyB bodyC selectedV selectedW) := by
    dsimp [F1.Q010.numeral, F1.Q010.iterTerm, ApplicationForm.body]
    exact .lam fKind inner

  have rowKind (i : Fin n) :
      F1.HasKind (ds i)
        (ApplicationForm.body xs zs (b i) (c i) (vs i) (ws i)) .star := by
    dsimp [ApplicationForm.body]
    exact .arr
      (.arr
        (F1.Boundary.kind_subst (kb i)
          (fun {j k} h hk => first_valid (kv i) h hk))
        (quant_kind zsFirst (kc i)))
      (.arr (quant_kind xsFirst (kb i))
        (F1.Boundary.kind_subst (kc i)
          (fun {j k} h hk => first_valid (kw i) h hk)))

  have select (i : Fin n) :
      Conv
        ((ApplicationForm.body xs zs bodyB bodyC selectedV selectedW).subst
          (chosen (block i) i).value)
        (ApplicationForm.body xs zs (b i) (c i) (vs i) (ws i)) := by
    let s := (chosen (block i) i).value
    have bDomainSelect :
        Conv
          ((bodyB.subst (liftSubN xs.length s)).subst
            (prefixSub (selectedV.map (fun x => x.subst s))))
          ((b i).subst (prefixSub (vs i))) := by
      simpa [s, shiftPast_nil, liftSubN] using bodyBResultSelectLifted i
    have cDomainSelect :
        Conv
          ((bodyC.subst (liftSubN zs.length s)).subst
            (prefixSub (selectedW.map (fun x => x.subst s))))
          ((c i).subst (prefixSub (ws i))) := by
      simpa [s, shiftPast_nil, liftSubN] using bodyCResultSelectLifted i
    have expanded := ApplicationForm.body_sub xs zs bodyB bodyC selectedV selectedW
      (first_arguments_length selectedVArgs)
      (first_arguments_length selectedWArgs) s
    rw [expanded]
    exact .arr
      (.arr bDomainSelect (quantify_conv zs (bodyCSelect i)))
      (.arr (quantify_conv xs (bodyBSelect i)) cDomainSelect)

  exact close_family ctx firstBig block prod
    (fun i => ApplicationForm.body xs zs (b i) (c i) (vs i) (ws i))
    rowKind select

/-! The selector construction also covers a family with no callers. -/
theorem empty_family :
    ∃ p, F1.HasType [] [] (F1.Q010.numeral 1) p ∧
      ∀ _i : Fin 0, F1.HasType [] [p] (.var 0) (.var 0) := by
  let ds : Fin 0 → List Kind := fun i => i.elim0
  let b : Fin 0 → Ty := fun i => i.elim0
  let c : Fin 0 → Ty := fun i => i.elim0
  let vs : Fin 0 → List Ty := fun i => i.elim0
  let ws : Fin 0 → List Ty := fun i => i.elim0
  obtain ⟨p, hp, _⟩ := join_rows (n := 0) [] [] trivial trivial ds b c vs ws
    (fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0)
    (fun i => i.elim0) (fun i => i.elim0)
  exact ⟨p, hp, fun i => i.elim0⟩

private abbrev U : Ty := .all .star (.arr (.var 0) (.var 0))
private abbrev V : Ty := .arr U U

private theorem uKind : F1.HasKind [] U .star :=
  .all (.arr (.var rfl) (.var rfl))

private theorem vKind : F1.HasKind [] V .star := .arr uKind uKind

private def pair (l r : Ty) (i : Fin 2) : Ty :=
  if i.val = 0 then l else r

private def argPair (l r : Ty) (i : Fin 2) : List Ty := [pair l r i]

private def rowB (i : Fin 2) : Ty :=
  pair (.var 0) (.arr (.var 0) (.var 0)) i

private def rowC (i : Fin 2) : Ty :=
  pair (.var 0) (.arr (.var 0) (.var 0)) i

private def rowV (i : Fin 2) : List Ty := argPair U V i
private def rowW (i : Fin 2) : List Ty := argPair U V i

private theorem rowBKind (i : Fin 2) :
    F1.HasKind [.star] (rowB i) .star := by
  unfold rowB pair
  split
  · exact .var (by simp)
  · exact .arr (.var (by simp)) (.var (by simp))

private theorem rowCKind (i : Fin 2) :
    F1.HasKind [.star] (rowC i) .star := by
  unfold rowC pair
  split
  · exact .var (by simp)
  · exact .arr (.var (by simp)) (.var (by simp))

private theorem rowVArgs (i : Fin 2) :
    FirstArguments [] [.star] (rowV i) := by
  unfold rowV argPair pair
  split
  · exact .cons uKind .nil
  · exact .cons vKind .nil

private theorem rowWArgs (i : Fin 2) :
    FirstArguments [] [.star] (rowW i) := by
  exact rowVArgs i

private theorem rowContext (i : Fin 2) : F1.FirstContext [] := trivial

/-! Two rows differ both in their quantified bodies and in the constructor
arguments selected for those bodies. -/
theorem different_rows :
    ∃ p, F1.HasType [] [] (F1.Q010.numeral 1) p ∧
      F1.HasType [] [p] (.var 0)
        (ApplicationForm.body [.star] [.star] (rowB 0) (rowC 0) (rowV 0) (rowW 0)) ∧
      F1.HasType [] [p] (.var 0)
        (ApplicationForm.body [.star] [.star] (rowB 1) (rowC 1) (rowV 1) (rowW 1)) := by
  obtain ⟨p, hp, look⟩ := join_rows (n := 2) [.star] [.star]
    (⟨inferInstance, trivial⟩) (⟨inferInstance, trivial⟩)
    (fun _ : Fin 2 => []) rowB rowC rowV rowW rowContext
    (fun i => by simpa using rowBKind i)
    (fun i => by simpa using rowCKind i)
    rowVArgs rowWArgs
  exact ⟨p, hp, look 0, look 1⟩

end FrontierResearch.Lowering.ApplicationFamilies
