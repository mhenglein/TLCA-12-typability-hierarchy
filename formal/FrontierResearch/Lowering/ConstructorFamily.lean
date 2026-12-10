import FrontierResearch.Lowering.ConstructorForm
import FrontierResearch.Lowering.VectorFamilies

/-! A finite-family supplier for the same constructor list at both ends of an
application.  The input and result templates may be arbitrary first-order
types in the shared constructor prefix. -/
namespace FrontierResearch.Lowering.ConstructorFamily

open Problem5 Problem5.Omega ConversionCore ConversionNormal
open FiniteClients OpenObservations FamilyContexts QuantifiedClients
  GenericInterfaceSelectors BinderMaps DomainHeads
open SimultaneousInputs PointwiseChoice VectorFamilies
open ConstructorForm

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

private theorem first_to_arguments (args : FirstArguments d ks xs) :
    Arguments d ks xs := by
  induction args with
  | nil => exact .nil
  | cons hx tail ih => exact .cons (F1.Embedding.hasKind_embed hx) ih

/-! The same first-order input vector is selected before either body family is
combined.  The two families below therefore share one declaration. -/
theorem join_rows (ks : List Kind)
    (ksFirst : F1.FirstContext ks)
    (ds : Fin n → List Kind)
    (domain result : Fin n → Ty)
    (vs : Fin n → List Ty)
    (ctx : ∀ i, F1.FirstContext (ds i))
    (kd : ∀ i, F1.HasKind (ks ++ ds i) (domain i) .star)
    (kr : ∀ i, F1.HasKind (ks ++ ds i) (result i) .star)
    (kv : ∀ i, FirstArguments (ds i) ks (vs i)) :
    ∃ p, F1.HasType [] [] (F1.Q010.numeral 1) p ∧
      ∀ i, F1.HasType [] [p] (.var 0)
        (quantify (ds i)
          (ConstructorForm.body ks (domain i) (result i) (vs i))) := by
  obtain ⟨big, firstBig, blocks⟩ := common_blocks ds ctx
  let block (i : Fin n) := Classical.choice (blocks i)
  let allKs := arrows n .star :: big

  obtain ⟨selectedInputs, selectedArgs, select⟩ :=
    VectorFamilies.select_inputs ks [] ksFirst (by trivial) ds vs ctx block kv

  let bodyD := combined ks block domain
  let bodyR := combined ks block result
  have bodyDKind : F1.HasKind (ks ++ allKs) bodyD .star := by
    exact combined_kind ks block domain kd
  have bodyRKind : F1.HasKind (ks ++ allKs) bodyR .star := by
    exact combined_kind ks block result kr
  have bodyDSubKind :
      F1.HasKind allKs (bodyD.subst (prefixSub selectedInputs)) .star :=
    F1.Boundary.kind_subst bodyDKind (fun h hk => first_valid selectedArgs h hk)
  have bodyRSubKind :
      F1.HasKind allKs (bodyR.subst (prefixSub selectedInputs)) .star :=
    F1.Boundary.kind_subst bodyRKind (fun h hk => first_valid selectedArgs h hk)
  have operatorKind : F1.HasKind allKs (quantify ks (.arr bodyD bodyR)) .star :=
    quant_kind ksFirst (.arr bodyDKind bodyRKind)
  let sharedType : Ty :=
    ConstructorForm.body ks bodyD bodyR selectedInputs
  have sharedKind : F1.HasKind allKs sharedType .star := by
    dsimp [sharedType, ConstructorForm.body]
    exact .arr operatorKind (.arr bodyDSubKind bodyRSubKind)

  have fVar : F1.HasType allKs
      [bodyD.subst (prefixSub selectedInputs), quantify ks (.arr bodyD bodyR)]
      (.var 1) (quantify ks (.arr bodyD bodyR)) :=
    .var (by simp) operatorKind
  have xVar : F1.HasType allKs
      [bodyD.subst (prefixSub selectedInputs), quantify ks (.arr bodyD bodyR)]
      (.var 0) (bodyD.subst (prefixSub selectedInputs)) :=
    .var (by simp) bodyDSubKind
  have fAt : F1.HasType allKs
      [bodyD.subst (prefixSub selectedInputs), quantify ks (.arr bodyD bodyR)]
      (.var 1) (.arr (bodyD.subst (prefixSub selectedInputs))
        (bodyR.subst (prefixSub selectedInputs))) := by
    exact specialize_prefix_dep ksFirst selectedArgs (.arr bodyDKind bodyRKind) fVar
  have applied : F1.HasType allKs
      [bodyD.subst (prefixSub selectedInputs), quantify ks (.arr bodyD bodyR)]
      (.app (.var 1) (.var 0)) (bodyR.subst (prefixSub selectedInputs)) :=
    .app fAt xVar
  have inner : F1.HasType allKs
      [quantify ks (.arr bodyD bodyR)]
      (.lam (.app (.var 1) (.var 0)))
      (.arr (bodyD.subst (prefixSub selectedInputs))
        (bodyR.subst (prefixSub selectedInputs))) :=
    .lam bodyDSubKind applied
  have prod : F1.HasType allKs [] (F1.Q010.numeral 1) sharedType := by
    dsimp [sharedType, ConstructorForm.body]
    exact .lam operatorKind inner
  have allFirst : F1.FirstContext allKs := ⟨inferInstance, firstBig⟩
  have prodClosed : F1.HasType [] [] (F1.Q010.numeral 1) (quantify allKs sharedType) :=
    close_supplier allFirst prod
  have sharedProper := F1.Boundary.typing_is_proper prod

  have rowKind (i : Fin n) :
      F1.HasKind (ds i)
        (ConstructorForm.body ks (domain i) (result i) (vs i)) .star := by
    dsimp [ConstructorForm.body]
    exact .arr
      (quant_kind ksFirst (.arr (kd i) (kr i)))
      (.arr
        (F1.Boundary.kind_subst (kd i)
          (fun {j k} h hk => first_valid (kv i) h hk))
        (F1.Boundary.kind_subst (kr i)
          (fun {j k} h hk => first_valid (kv i) h hk)))

  have selectRow (i : Fin n) :
      Conv (sharedType.subst (chosen (block i) i).value)
        (ConstructorForm.body ks (domain i) (result i) (vs i)) := by
    let s := (chosen (block i) i).value
    have domainBodySelect :
        Conv (bodyD.subst (liftSubN ks.length s)) (domain i) := by
      simpa [bodyD] using combined_select ks block domain kd i
    have resultBodySelect :
        Conv (bodyR.subst (liftSubN ks.length s)) (result i) := by
      simpa [bodyR] using combined_select ks block result kr i
    have domainSelect :
        Conv
          ((bodyD.subst (liftSubN ks.length s)).subst
            (prefixSub (selectedInputs.map (fun x => x.subst s))))
          ((domain i).subst (prefixSub (vs i))) := by
      have h := select domain kd i
      simpa [s, bodyD, shiftPast_nil, liftSubN] using h
    have resultSelect :
        Conv
          ((bodyR.subst (liftSubN ks.length s)).subst
            (prefixSub (selectedInputs.map (fun x => x.subst s))))
          ((result i).subst (prefixSub (vs i))) := by
      have h := select result kr i
      simpa [s, bodyR, shiftPast_nil, liftSubN] using h
    have expanded := ConstructorForm.body_sub ks bodyD bodyR selectedInputs
      (first_arguments_length selectedArgs) s
    rw [expanded]
    exact .arr
      (quantify_conv ks (.arr domainBodySelect resultBodySelect))
      (.arr domainSelect resultSelect)

  exact close_family ctx firstBig block prod
    (fun i => ConstructorForm.body ks (domain i) (result i) (vs i))
    rowKind selectRow

/-! The empty family uses the same construction; no caller is needed to choose
a block or an input row. -/
theorem empty_family :
    ∃ p, F1.HasType [] [] (F1.Q010.numeral 1) p ∧
      ∀ _i : Fin 0, F1.HasType [] [p] (.var 0) (.var 0) := by
  let ds : Fin 0 → List Kind := fun i => i.elim0
  let domain : Fin 0 → Ty := fun i => i.elim0
  let result : Fin 0 → Ty := fun i => i.elim0
  let vs : Fin 0 → List Ty := fun i => i.elim0
  obtain ⟨p, hp, _⟩ := join_rows (n := 0) [] trivial ds domain result vs
    (fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0)
    (fun i => i.elim0)
  exact ⟨p, hp, fun i => i.elim0⟩

end FrontierResearch.Lowering.ConstructorFamily
