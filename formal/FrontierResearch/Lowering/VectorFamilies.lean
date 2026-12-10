import FrontierResearch.Lowering.BinderMaps
import FrontierResearch.Lowering.FamilyContexts
import FrontierResearch.Lowering.SimultaneousInputs

/-! Finite families with several first-order argument and result binders.

The source body `b` is scoped by `as ++ ds`.  A caller supplies one list of
arguments in the result context `rs ++ ds`.  `shiftPast as rs` inserts the
result binders after the argument binders, so `prefixSub` can instantiate the
argument list without changing the caller's result or ambient variables.
-/
namespace FrontierResearch.Lowering.VectorFamilies

open Problem5 Problem5.Omega ConversionCore ConversionNormal
open FiniteClients OpenObservations FamilyContexts QuantifiedClients
  GenericInterfaceSelectors BinderMaps
open SimultaneousInputs PointwiseChoice

private theorem omega_args {d : List Kind} {ks : List Kind} {xs : List Ty}
    (args : FirstArguments d ks xs) : DomainHeads.Arguments d ks xs := by
  induction args with
  | nil => exact .nil
  | cons hx tail ih => exact .cons (F1.Embedding.hasKind_embed hx) ih

theorem first_arguments_length {d : List Kind} {ks : List Kind} {xs : List Ty}
    (args : FirstArguments d ks xs) : xs.length = ks.length := by
  induction args <;> simp_all

private theorem first_valid {d ks : List Kind} {xs : List Ty}
    (args : FirstArguments d ks xs) (h : (ks ++ d)[i]? = some k)
    (_hk : F1.FirstKind k) : F1.HasKind d (prefixSub xs i) k := by
  induction args generalizing i k with
  | nil => exact .var h
  | cons kx tail ih =>
    cases i with
    | zero => cases h; exact kx
    | succ i => exact ih h inferInstance

private theorem first_arg_kind {d ks : List Kind} {xs : List Ty}
    (args : FirstArguments d ks xs) (j : Fin ks.length) :
    F1.HasKind d (xs.get ⟨j.val, by rw [first_arguments_length args]; exact j.isLt⟩)
      (ks.get j) := by
  induction args with
  | nil => exact False.elim (Nat.not_lt_zero _ j.isLt)
  | cons hx tail ih =>
    refine Fin.cases ?_ (fun j => ?_) j
    · exact hx
    · exact ih j

private theorem first_arguments_ofFn {d : List Kind} {ks : List Kind}
    (v : Fin ks.length → Ty)
    (hv : ∀ j, F1.HasKind d (v j) (ks.get j)) :
    FirstArguments d ks (List.ofFn v) := by
  induction ks with
  | nil => exact .nil
  | cons k ks ih =>
    have head : F1.HasKind d (v (0 : Fin (k :: ks).length)) k := by
      simpa using hv (0 : Fin (k :: ks).length)
    have tail : ∀ j : Fin ks.length, F1.HasKind d (v j.succ) (ks.get j) := by
      intro j
      simpa using hv j.succ
    have rest := ih (v := fun j => v j.succ) tail
    simpa only [List.ofFn_succ] using (FirstArguments.cons head rest)

private theorem lifted_var (rs : List Kind) (h : F1.HasKind d a .star) :
    F1.HasType (rs ++ d) [FiniteClients.renameDepth rs.length a] (.var 0)
      (FiniteClients.renameDepth rs.length a) := by
  have shifted := BinderMaps.shiftPast_kind (as := []) (rs := rs) h
  change F1.HasKind (rs ++ d) (a.rename (fun j => rs.length + j)) .star at shifted
  rw [← shift_eq] at shifted
  exact .var rfl shifted

private theorem close_prefix (rs : List Kind) (first : F1.FirstContext rs)
    (h : F1.HasType (rs ++ d)
    [FiniteClients.renameDepth rs.length a] m t) :
    F1.HasType d [a] m (quantify rs t) := by
  induction rs generalizing d t with
  | nil => simpa [FiniteClients.renameDepth, quantify] using h
  | cons q rs ih =>
    letI : F1.FirstKind q := first.1
    have decl : FiniteClients.renameDepth (q :: rs).length a =
        (FiniteClients.renameDepth rs.length a).rename Nat.succ := by
      rfl
    rw [decl] at h
    exact ih (first := first.2) (F1.HasType.gen h)

private theorem conv_subst (h : Conv a b) (s : Nat → Ty) :
    Conv (a.subst s) (b.subst s) := by
  induction h generalizing s with
  | refl => exact .refl
  | sym _ ih => exact .sym (ih s)
  | trans _ _ ih₁ ih₂ => exact .trans (ih₁ s) (ih₂ s)
  | beta => rw [instSub]; exact .beta
  | arr _ _ ih₁ ih₂ => exact .arr (ih₁ s) (ih₂ s)
  | all _ ih => exact .all (ih (liftSub s))
  | abs _ ih => exact .abs (ih (liftSub s))
  | app _ _ ih₁ ih₂ => exact .app (ih₁ s) (ih₂ s)

private theorem specialize_prefix_dep {ks d : List Kind} {xs : List Ty}
    (first : F1.FirstContext ks) (args : FirstArguments d ks xs)
    (kt : F1.HasKind (ks ++ d) t .star)
    (h : F1.HasType d g m (quantify ks t)) :
    F1.HasType d g m (t.subst (prefixSub xs)) := by
  induction ks generalizing d xs t with
  | nil =>
    cases args
    rw [show prefixSub ([] : List Ty) = Ty.var from rfl, tyIdentity]
    simpa only [quantify] using h
  | cons q ks ih =>
    cases args with
    | @cons x _ tail xs hx rest =>
      letI : F1.FirstKind q := first.1
      have kt' : F1.HasKind (ks ++ d) (.all q t) .star := .all kt
      have opened := ih first.2 rest kt' h
      change F1.HasType d g m (.all q (t.subst (liftSub (prefixSub xs)))) at opened
      have inst := F1.HasType.inst opened hx
      change F1.HasType d g m
        (instantiate (t.subst (liftSub (prefixSub xs))) x) at inst
      rw [instantiate_prefix] at inst
      exact inst

/-- The simultaneous-input theorem with first-order premises throughout. -/
theorem replace_inputs {d ks : List Kind} {xs : List Ty}
    (args : FirstArguments d ks xs) (low : F1.FirstContext ks)
    (ctx : F1.FirstContext d) :
    ∃ ys, FirstArguments d ks ys ∧ ∀ {b t},
      F1.HasKind (ks ++ d) b .star → F1.HasKind d t .star →
      Conv (b.subst (prefixSub xs)) t →
      F1.Conv d .star (b.subst (prefixSub ys)) t := by
  exact all_observations (omega_args args) low ctx

/-! The full finite-row join is kept below the small-input interface.  The
    proof first chooses one shared selector for the result body, then one
    pointwise selector for each argument binder. -/

theorem join_rows (as rs : List Kind)
    (asFirst : F1.FirstContext as) (rsFirst : F1.FirstContext rs)
    (ds : Fin n → List Kind) (b : Fin n → Ty) (vs : Fin n → List Ty)
    (ctx : ∀ i, F1.FirstContext (ds i))
    (kb : ∀ i, F1.HasKind (as ++ ds i) (b i) .star)
    (kv : ∀ i, FirstArguments (rs ++ ds i) as (vs i)) :
    ∃ p, F1.HasType [] [] Term.identity p ∧
      ∀ i, F1.HasType [] [p] (.var 0)
        (quantify (ds i) (resultBody as rs (b i) (vs i))) := by
  obtain ⟨big, firstBig, blocks⟩ := common_blocks ds ctx
  let block (i : Fin n) := Classical.choice (blocks i)
  let allKs := arrows n .star :: big
  let body := combined as block b
  have bodyKind : F1.HasKind (as ++ allKs) body .star :=
    combined_kind as block b kb

  let replacement (i : Fin n) :=
    replace_inputs (kv i) asFirst (first_append rsFirst (ctx i))
  let ys (i : Fin n) := Classical.choose (replacement i)
  let yargs (i : Fin n) := (Classical.choose_spec (replacement i)).1
  have ysArgs (i : Fin n) : FirstArguments (rs ++ ds i) as (ys i) := by
    exact yargs i
  have ysObs (i : Fin n) :
      ∀ {bb tt}, F1.HasKind (as ++ (rs ++ ds i)) bb .star →
        F1.HasKind (rs ++ ds i) tt .star →
        Conv (bb.subst (prefixSub (vs i))) tt →
        F1.Conv (rs ++ ds i) .star
          (bb.subst (prefixSub (ys i))) tt := by
    exact (Classical.choose_spec (replacement i)).2

  let inputAt (j : Fin as.length) (i : Fin n) : Ty :=
    (ys i).get ⟨j.val, by rw [first_arguments_length (ysArgs i)]; exact j.isLt⟩
  let inputRow (j : Fin as.length) (i : Fin n) : Ty :=
    (inputAt j i).rename (under rs (chosen (block i) i)).index
  have inputRowKind (j : Fin as.length) (i : Fin n) :
      F1.HasKind (rs ++ allKs) (inputRow j i) (as.get j) := by
    exact place_kind (under rs (chosen (block i) i)) (first_arg_kind (ysArgs i) j)

  let selector : Ty := .var rs.length
  have selectorKind :
      F1.HasKind (rs ++ allKs) selector (arrows n .star) := by
    dsimp [selector, allKs]
    exact .var (by simp)

  have argFirst (j : Fin as.length) : F1.FirstKind (as.get j) := by
    have look : as[j.val]? = some (as.get j) := List.getElem?_eq_getElem j.isLt
    exact Inhabitation.first_context_kind asFirst look

  let inputChoice (j : Fin as.length) : Ty :=
    choose (as.get j) selector (fun i => inputRow j i)
  have inputChoiceKind (j : Fin as.length) :
      F1.HasKind (rs ++ allKs) (inputChoice j) (as.get j) := by
    letI : F1.FirstKind (as.get j) := argFirst j
    dsimp [inputChoice]
    exact choose_kind (as.get j) selector (fun i => inputRow j i)
      selectorKind (inputRowKind j)

  let selectedInputs : List Ty := List.ofFn inputChoice
  have selectedArgs : FirstArguments (rs ++ allKs) as selectedInputs := by
    dsimp [selectedInputs]
    exact first_arguments_ofFn (v := inputChoice) inputChoiceKind

  have shiftedBodyKind :
      F1.HasKind (as ++ (rs ++ allKs)) (shiftPast as rs body) .star :=
    shiftPast_kind bodyKind
  have resultInnerKind :
      F1.HasKind (rs ++ allKs)
        ((shiftPast as rs body).subst (prefixSub selectedInputs)) .star :=
    F1.Boundary.kind_subst shiftedBodyKind
      (fun h hk => first_valid selectedArgs h hk)
  have domainKind : F1.HasKind allKs (quantify as body) .star :=
    quant_kind asFirst bodyKind
  have resultKind :
      F1.HasKind allKs
        (quantify rs ((shiftPast as rs body).subst (prefixSub selectedInputs)))
        .star :=
    quant_kind rsFirst resultInnerKind

  let sharedType : Ty := resultBody as rs body selectedInputs
  have sharedKind : F1.HasKind allKs sharedType .star := by
    dsimp [sharedType, resultBody]
    exact .arr domainKind resultKind

  have lifted : F1.HasType (rs ++ allKs)
      [FiniteClients.renameDepth rs.length (quantify as body)] (.var 0)
      (FiniteClients.renameDepth rs.length (quantify as body)) :=
    lifted_var rs domainKind
  rw [shifted_quantify as rs body] at lifted
  have instantiated := specialize_prefix_dep asFirst selectedArgs shiftedBodyKind lifted
  rw [← shifted_quantify as rs body] at instantiated
  have opened := close_prefix (d := allKs) (a := quantify as body)
    rs rsFirst instantiated
  have prod : F1.HasType allKs [] Term.identity sharedType := by
    dsimp [sharedType, resultBody]
    exact .lam domainKind opened

  have rowKind (i : Fin n) :
      F1.HasKind (ds i) (resultBody as rs (b i) (vs i)) .star := by
    dsimp [resultBody]
    apply F1.HasKind.arr
    · exact quant_kind asFirst (kb i)
    · apply quant_kind rsFirst
      apply F1.Boundary.kind_subst (shiftPast_kind (kb i))
      intro j k hj hk
      exact first_valid (kv i) hj hk

  have select (i : Fin n) :
      Conv (sharedType.subst (chosen (block i) i).value)
        (resultBody as rs (b i) (vs i)) := by
    let selected := chosen (block i) i
    let s : Nat → Ty := selected.value
    let srs : Nat → Ty := liftSubN rs.length s
    have bodySelect : Conv (body.subst (liftSubN as.length s)) (b i) := by
      simpa only [body, selected, s] using (combined_select as block b kb i)
    have projectionClosed (m : Nat) : renameDepth m (projection i) = projection i := by
      induction m with
      | zero => rfl
      | succ m ih =>
        change (renameDepth m (projection i)).rename Nat.succ = projection i
        rw [ih, ← ConversionNormal.substVarRename]
        exact Shared.closed_omega_sub
          (F1.Embedding.hasKind_embed (projection_kind (d := []) i)) _
    have selectorSub : selector.subst srs = projection i := by
      dsimp [selector, srs, s]
      change liftSubN rs.length selected.value (rs.length + 0) = projection i
      rw [liftSubN_at]
      exact projectionClosed _
    have inputRestore (j : Fin as.length) :
        (inputRow j i).subst srs = inputAt j i := by
      dsimp [inputRow, srs, s]
      rw [← under_value]
      exact restore (under rs selected)
        (first_arg_kind (ysArgs i) j)
    have inputChoiceSub (j : Fin as.length) :
        (inputChoice j).subst srs =
          choose (as.get j) (projection i)
            (fun h => (inputRow j h).subst srs) := by
      dsimp [inputChoice]
      rw [choose_sub, selectorSub]
    let chosenInputsAt : List Ty :=
      List.ofFn (fun j => choose (as.get j) (projection i)
        (fun h => (inputRow j h).subst srs))
    have selectedMap :
        selectedInputs.map (fun x => x.subst srs) =
          chosenInputsAt := by
      dsimp [selectedInputs]
      rw [List.map_ofFn]
      dsimp [chosenInputsAt]
      congr 1
      funext j
      exact inputChoiceSub j
    have inputAtList : List.ofFn (fun j => inputAt j i) = ys i := by
      apply List.ext_getElem
      · simp [first_arguments_length (ysArgs i)]
      · intro j h₁ h₂
        simp [inputAt]
    have selectedBody :
        Conv (((shiftPast as rs body).subst (prefixSub selectedInputs)).subst srs)
          ((shiftPast as rs (b i)).subst
            (prefixSub chosenInputsAt)) := by
      rw [subst_prefix]
      rw [first_arguments_length selectedArgs, selectedMap]
      rw [shift_subst]
      apply conv_subst
      exact convRename bodySelect (liftRenN as.length (fun j => rs.length + j))
    have columns := observes_columns asFirst
      (first_append rsFirst (ctx i))
      (fun j h => (inputRow j h).subst srs) i
      (shiftPast_kind (kb i))
    have columnsRow :
        Conv ((shiftPast as rs (b i)).subst (prefixSub chosenInputsAt))
          ((shiftPast as rs (b i)).subst (prefixSub (ys i))) := by
      have columns' := columns
      simp only [inputRestore] at columns'
      rw [inputAtList] at columns'
      simpa [chosenInputsAt] using columns'
    have originalInnerKind :
        F1.HasKind (rs ++ ds i)
          ((shiftPast as rs (b i)).subst (prefixSub (vs i))) .star := by
      apply F1.Boundary.kind_subst (shiftPast_kind (kb i))
      intro j k hj hk
      exact first_valid (kv i) hj hk
    have replacement :
        Conv ((shiftPast as rs (b i)).subst (prefixSub (ys i)))
          ((shiftPast as rs (b i)).subst (prefixSub (vs i))) := by
      exact F1.Embedding.conv_embed
        (ysObs i (shiftPast_kind (kb i)) originalInnerKind .refl)
    have resultSub :
        Conv (sharedType.subst s)
          (resultBody as rs (b i) (vs i)) := by
      dsimp [sharedType, resultBody]
      simp only [Ty.subst]
      change Conv
        (.arr ((quantify as body).subst s)
          ((quantify rs ((shiftPast as rs body).subst (prefixSub selectedInputs))).subst
            s))
        (.arr (quantify as (b i))
          (quantify rs ((shiftPast as rs (b i)).subst (prefixSub (vs i)))))
      rw [IdentityDomain.quantify_subst, IdentityDomain.quantify_subst]
      exact .arr (quantify_conv as bodySelect)
        (quantify_conv rs (selectedBody.trans (columnsRow.trans replacement)))
    exact resultSub

  obtain ⟨p, prodClosed, look⟩ := close_family ctx firstBig block prod
    (fun i => resultBody as rs (b i) (vs i)) rowKind select
  exact ⟨p, prodClosed, look⟩

end FrontierResearch.Lowering.VectorFamilies
