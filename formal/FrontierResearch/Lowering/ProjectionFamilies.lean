import FrontierResearch.Lowering.ProjectionForm
import FrontierResearch.Lowering.FamilyContexts
import FrontierResearch.Lowering.PointwiseChoice
import FrontierResearch.Lowering.SimultaneousInputs
import FrontierResearch.Lowering.VectorFamilies

/-! A finite first-order family for the first projection.

The shared K declaration has one caller selector.  The selector is used in
three places: the retained domain, the discarded domain between the arrows,
and every argument used to instantiate the retained body.  The proof keeps
the two arrow positions separate; in particular, the middle quantifiers are
introduced around the discarded argument rather than silently moved past it.
-/
namespace FrontierResearch.Lowering.ProjectionFamilies

open Problem5 Problem5.Omega ConversionCore ConversionNormal
open FiniteClients OpenObservations FamilyContexts QuantifiedClients
open VectorFamilies
open GenericInterfaceSelectors BinderMaps
open SimultaneousInputs PointwiseChoice

private theorem rename_join (l r : List Kind) (t : Ty) :
    renameDepth l.length (renameDepth r.length t) =
      renameDepth (l ++ r).length t := by
  induction l with
  | nil => rfl
  | cons q l ih =>
    change (renameDepth l.length (renameDepth r.length t)).rename Nat.succ =
      (renameDepth (l ++ r).length t).rename Nat.succ
    rw [ih]

private theorem generalize_prefix (ks : List Kind) (first : F1.FirstContext ks)
    (h : F1.HasType (ks ++ d) (g.map (renameDepth ks.length)) m t) :
    F1.HasType d g m (quantify ks t) := by
  induction ks generalizing d g m t with
  | nil => simpa [renameDepth, quantify] using h
  | cons q ks ih =>
    letI : F1.FirstKind q := first.1
    apply ih (first := first.2) (d := d) (g := g) (m := m) (t := .all q t)
    apply F1.HasType.gen
    simpa [List.map_map, Function.comp_def, renameDepth,
      Nat.succ_eq_add_one] using h


private theorem projection_closed (i : Fin n) (m : Nat) :
    renameDepth m (projection i) = projection i := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change (renameDepth m (projection i)).rename Nat.succ = projection i
    rw [ih, ← ConversionNormal.substVarRename]
    exact Shared.closed_omega_sub
      (F1.Embedding.hasKind_embed (projection_kind (d := []) i)) _

/-- One closed F₁ declaration of K serves every finite family of exact
first-order callers of the displayed projection form.  The discarded domain
may mention the middle binders. -/
theorem join_rows (as ms rs : List Kind)
    (asFirst : F1.FirstContext as) (msFirst : F1.FirstContext ms)
    (rsFirst : F1.FirstContext rs)
    (ds : Fin n → List Kind) (b e : Fin n → Ty) (vs : Fin n → List Ty)
    (ctx : ∀ i, F1.FirstContext (ds i))
    (kb : ∀ i, F1.HasKind (as ++ ds i) (b i) .star)
    (ke : ∀ i, F1.HasKind (ms ++ ds i) (e i) .star)
    (kv : ∀ i, FirstArguments ((rs ++ ms) ++ ds i) as (vs i)) :
    ∃ p, F1.HasType [] [] Term.kestrel p ∧
      ∀ i, F1.HasType [] [p] (.var 0)
        (quantify (ds i) (ProjectionForm.body as ms rs (b i) (e i) (vs i))) := by
  obtain ⟨big, firstBig, blocks⟩ := common_blocks ds ctx
  let block (i : Fin n) := Classical.choice (blocks i)
  let allKs := arrows n .star :: big
  let body := combined as block b
  let discard := combined ms block e
  have bodyKind : F1.HasKind (as ++ allKs) body .star :=
    combined_kind as block b kb
  have discardKind : F1.HasKind (ms ++ allKs) discard .star :=
    combined_kind ms block e ke

  let inputAt (j : Fin as.length) (i : Fin n) : Ty :=
    (vs i).get ⟨j.val, by rw [first_arguments_length (kv i)]; exact j.isLt⟩
  let inputRow (j : Fin as.length) (i : Fin n) : Ty :=
    (inputAt j i).rename (under (rs ++ ms) (chosen (block i) i)).index
  have inputRowKind (j : Fin as.length) (i : Fin n) :
      F1.HasKind ((rs ++ ms) ++ allKs) (inputRow j i) (as.get j) := by
    exact place_kind (under (rs ++ ms) (chosen (block i) i)) (first_arg_kind (kv i) j)

  let selector : Ty := .var (rs ++ ms).length
  have selectorKind :
      F1.HasKind ((rs ++ ms) ++ allKs) selector (arrows n .star) := by
    dsimp [selector, allKs]
    exact .var (by simp)

  have argFirst (j : Fin as.length) : F1.FirstKind (as.get j) := by
    have look : as[j.val]? = some (as.get j) := List.getElem?_eq_getElem j.isLt
    exact Inhabitation.first_context_kind asFirst look

  let inputChoice (j : Fin as.length) : Ty :=
    choose (as.get j) selector (fun i => inputRow j i)
  have inputChoiceKind (j : Fin as.length) :
      F1.HasKind ((rs ++ ms) ++ allKs) (inputChoice j) (as.get j) := by
    letI : F1.FirstKind (as.get j) := argFirst j
    dsimp [inputChoice]
    exact choose_kind (as.get j) selector (fun i => inputRow j i)
      selectorKind (inputRowKind j)

  let selectedInputs : List Ty := List.ofFn inputChoice
  have selectedArgs :
      FirstArguments ((rs ++ ms) ++ allKs) as selectedInputs := by
    dsimp [selectedInputs]
    exact first_arguments_ofFn (v := inputChoice) inputChoiceKind

  have shiftedBodyKind :
      F1.HasKind (as ++ ((rs ++ ms) ++ allKs))
        (shiftPast as (rs ++ ms) body) .star :=
    shiftPast_kind bodyKind
  have resultInnerKind :
      F1.HasKind ((rs ++ ms) ++ allKs)
        ((shiftPast as (rs ++ ms) body).subst (prefixSub selectedInputs)) .star :=
    F1.Boundary.kind_subst shiftedBodyKind
      (fun h hk => first_valid selectedArgs h hk)
  have resultKind :
      F1.HasKind (ms ++ allKs)
        (quantify rs ((shiftPast as (rs ++ ms) body).subst
          (prefixSub selectedInputs))) .star := by
    have resultInnerKind' :
        F1.HasKind (rs ++ (ms ++ allKs))
          ((shiftPast as (rs ++ ms) body).subst (prefixSub selectedInputs)) .star := by
      simpa only [List.append_assoc] using resultInnerKind
    have q := quant_kind (ks := rs) (d := ms ++ allKs) rsFirst resultInnerKind'
    simpa only [List.append_assoc] using q
  have domainKind : F1.HasKind allKs (quantify as body) .star :=
    quant_kind asFirst bodyKind
  let sharedType : Ty :=
    ProjectionForm.body as ms rs body discard selectedInputs

  have domainShiftKind :
      F1.HasKind ((rs ++ ms) ++ allKs)
        (renameDepth (rs ++ ms).length (quantify as body)) .star := by
    rw [shifted_quantify as (rs ++ ms) body]
    exact quant_kind asFirst shiftedBodyKind
  have xVar : F1.HasType ((rs ++ ms) ++ allKs)
      [renameDepth rs.length discard,
        renameDepth (rs ++ ms).length (quantify as body)] (.var 1)
      (renameDepth (rs ++ ms).length (quantify as body)) := by
    exact .var (by simp) domainShiftKind
  have xVar' : F1.HasType ((rs ++ ms) ++ allKs)
      [renameDepth rs.length discard,
        renameDepth (rs ++ ms).length (quantify as body)] (.var 1)
      (quantify as (shiftPast as (rs ++ ms) body)) := by
    rw [← shifted_quantify as (rs ++ ms) body]
    exact xVar
  have xInst : F1.HasType ((rs ++ ms) ++ allKs)
      [renameDepth rs.length discard,
        renameDepth (rs ++ ms).length (quantify as body)] (.var 1)
      ((shiftPast as (rs ++ ms) body).subst (prefixSub selectedInputs)) := by
    exact specialize_prefix_dep (ks := as) (d := (rs ++ ms) ++ allKs)
      asFirst selectedArgs shiftedBodyKind xVar'
  have xInst' : F1.HasType (rs ++ (ms ++ allKs))
      ([discard, renameDepth ms.length (quantify as body)].map
        (renameDepth rs.length)) (.var 1)
      ((shiftPast as (rs ++ ms) body).subst (prefixSub selectedInputs)) := by
    simpa only [List.append_assoc, List.map_cons, List.map_nil, rename_join] using xInst
  have afterRs : F1.HasType (ms ++ allKs)
      [discard, renameDepth ms.length (quantify as body)] (.var 1)
      (quantify rs ((shiftPast as (rs ++ ms) body).subst (prefixSub selectedInputs))) :=
    generalize_prefix rs rsFirst xInst'
  have innerLam : F1.HasType (ms ++ allKs)
      [renameDepth ms.length (quantify as body)]
      (.lam (.var 1))
      (.arr discard (quantify rs ((shiftPast as (rs ++ ms) body).subst
        (prefixSub selectedInputs)))) :=
    .lam discardKind afterRs
  have afterMs : F1.HasType allKs [quantify as body]
      (.lam (.var 1))
      (quantify ms (.arr discard (quantify rs ((shiftPast as (rs ++ ms) body).subst
        (prefixSub selectedInputs))))) :=
    generalize_prefix ms msFirst innerLam
  have prod : F1.HasType allKs [] Term.kestrel sharedType := by
    dsimp [sharedType, ProjectionForm.body]
    exact .lam domainKind afterMs

  have rowKind (i : Fin n) :
      F1.HasKind (ds i) (ProjectionForm.body as ms rs (b i) (e i) (vs i)) .star := by
    dsimp [ProjectionForm.body]
    apply F1.HasKind.arr
    · exact quant_kind asFirst (kb i)
    · apply quant_kind msFirst
      apply F1.HasKind.arr
      · exact ke i
      · apply quant_kind rsFirst
        apply F1.Boundary.kind_subst (shiftPast_kind (kb i))
        intro j k hj hk
        have args : FirstArguments (rs ++ (ms ++ ds i)) as (vs i) := by
          simpa only [List.append_assoc] using kv i
        have hj' : (as ++ (rs ++ (ms ++ ds i)))[j]? = some k := by
          simpa only [List.append_assoc] using hj
        exact first_valid args hj' hk

  have select (i : Fin n) :
      Conv (sharedType.subst (chosen (block i) i).value)
        (ProjectionForm.body as ms rs (b i) (e i) (vs i)) := by
    let selected := chosen (block i) i
    let s : Nat → Ty := selected.value
    let srm : Nat → Ty := liftSubN (rs ++ ms).length s
    have bodySelect : Conv (body.subst (liftSubN as.length s)) (b i) := by
      simpa only [body, selected, s] using (combined_select as block b kb i)
    have discardSelect : Conv (discard.subst (liftSubN ms.length s)) (e i) := by
      simpa only [discard, selected, s] using (combined_select ms block e ke i)
    have selectorSub : selector.subst srm = projection i := by
      dsimp [selector, srm, s]
      change liftSubN (rs ++ ms).length selected.value
        ((rs ++ ms).length + 0) = projection i
      rw [liftSubN_at]
      exact projection_closed _ _
    have inputRestore (j : Fin as.length) :
        (inputRow j i).subst srm = inputAt j i := by
      dsimp [inputRow, srm, s]
      rw [← under_value]
      exact restore (under (rs ++ ms) selected)
        (first_arg_kind (kv i) j)
    have inputChoiceSub (j : Fin as.length) :
        (inputChoice j).subst srm =
          choose (as.get j) (projection i)
            (fun h => (inputRow j h).subst srm) := by
      dsimp [inputChoice]
      rw [choose_sub, selectorSub]
    let chosenInputsAt : List Ty :=
      List.ofFn (fun j => choose (as.get j) (projection i)
        (fun h => (inputRow j h).subst srm))
    have selectedMap :
        selectedInputs.map (fun x => x.subst srm) = chosenInputsAt := by
      dsimp [selectedInputs]
      rw [List.map_ofFn]
      dsimp [chosenInputsAt]
      congr 1
      funext j
      exact inputChoiceSub j
    have inputAtList : List.ofFn (fun j => inputAt j i) = vs i := by
      apply List.ext_getElem
      · simp [first_arguments_length (kv i)]
      · intro j h₁ h₂
        simp [inputAt]
    have selectedBody :
        Conv (((shiftPast as (rs ++ ms) body).subst
          (prefixSub selectedInputs)).subst srm)
          ((shiftPast as (rs ++ ms) (b i)).subst
            (prefixSub chosenInputsAt)) := by
      rw [subst_prefix]
      rw [first_arguments_length selectedArgs, selectedMap]
      rw [shift_subst]
      exact Rigid.raw_sub
        (convRename bodySelect (liftRenN as.length (fun j => (rs ++ ms).length + j))) _
    have selectedBody' := selectedBody
    rw [subst_prefix] at selectedBody'
    rw [first_arguments_length selectedArgs, selectedMap] at selectedBody'
    rw [shift_subst] at selectedBody'
    have columns := observes_columns asFirst
      (first_append (first_append rsFirst msFirst) (ctx i))
      (fun j h => (inputRow j h).subst srm) i
      (shiftPast_kind (kb i))
    have columnsRow :
        Conv ((shiftPast as (rs ++ ms) (b i)).subst (prefixSub chosenInputsAt))
          ((shiftPast as (rs ++ ms) (b i)).subst (prefixSub (vs i))) := by
      have columns' := columns
      simp only [inputRestore] at columns'
      rw [inputAtList] at columns'
      simpa [chosenInputsAt] using columns'
    have whole :
        Conv (sharedType.subst s)
          (ProjectionForm.body as ms rs (b i) (e i) (vs i)) := by
      rw [show sharedType = ProjectionForm.body as ms rs body discard selectedInputs
        from rfl]
      rw [ProjectionForm.body_sub as ms rs body discard selectedInputs
        (first_arguments_length selectedArgs) s]
      rw [selectedMap]
      exact .arr (quantify_conv as bodySelect)
        (quantify_conv ms (.arr discardSelect
          (quantify_conv rs (selectedBody'.trans columnsRow))))
    exact whole

  obtain ⟨p, prodClosed, look⟩ := close_family ctx firstBig block prod
    (fun i => ProjectionForm.body as ms rs (b i) (e i) (vs i)) rowKind select
  exact ⟨p, prodClosed, look⟩

/-! A two-row control where the discarded type is the middle variable itself.
This exercises both the selector under `ms` and the retained input under
`rs ++ ms`. -/
private def controlDs : Fin 2 → List Kind := fun _ => []
private def controlB : Fin 2 → Ty := fun _ => .var 0
private def controlE : Fin 2 → Ty := fun _ => .var 0
private def controlVs : Fin 2 → List Ty := fun _ => [.var 0]

private theorem controlCtx (i : Fin 2) :
    F1.FirstContext (controlDs i) := trivial

private theorem controlBKind (i : Fin 2) :
    F1.HasKind ([.star] ++ controlDs i) (controlB i) .star := by
  exact .var (by simp [controlDs])

private theorem controlEKind (i : Fin 2) :
    F1.HasKind ([.star] ++ controlDs i) (controlE i) .star := by
  exact .var (by simp [controlDs])

private theorem controlInputs (i : Fin 2) :
    FirstArguments (([.star] ++ [.star]) ++ controlDs i) [.star]
      (controlVs i) := by
  exact .cons (.var (by simp [controlDs])) .nil

theorem middle_binder_control :
    ∃ p, F1.HasType [] [] Term.kestrel p ∧
      ∀ i, F1.HasType [] [p] (.var 0)
        (quantify (controlDs i) (ProjectionForm.body
          [.star] [.star] [.star] (controlB i) (controlE i) (controlVs i))) := by
  exact join_rows [.star] [.star] [.star]
    (⟨inferInstance, trivial⟩) (⟨inferInstance, trivial⟩)
    (⟨inferInstance, trivial⟩) controlDs controlB controlE controlVs
    controlCtx controlBKind controlEKind controlInputs

end FrontierResearch.Lowering.ProjectionFamilies
