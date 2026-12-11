import FrontierResearch.Lowering.ProperCode

/-! Unrestricted binary witnesses for the fixed Curry application λf.λx.f x. -/
namespace FrontierResearch.Lowering.BinaryLowering
open Problem5 Problem5.Omega OpenObservations GenericInterfaceSelectors
open BinaryRepresentations OperationExpressions

private theorem pair_kinds {v : Fin 14 → Ty} (kv : ∀ i, HasKind ctx (v i) .star)
    (i j : Fin 14) (s : Fin 2) : HasKind ctx (inputs v i j s) .star := by
  simp only [inputs]; split <;> apply kv

private theorem pair_call {v : Fin 14 → Ty} (kv : ∀ i, HasKind ctx (v i) .star)
    (kf : HasKind ctx f BinaryProbes.binary) (i j : Fin 14) :
    (ProperCode.operator (n := 2) kf).bind (inputs (fun x => ProperCode.encode (kv x)) i j) =
      ProperCode.encode (StateTransition.vector_kind (n := 2) kf (pair_kinds kv i j)) := by
  rw [← ProperCode.call (n := 2) kf (pair_kinds kv i j)]
  congr 1
  funext s
  by_cases h : s.val = 0 <;> simp [inputs,h]

/-- Every typing at the binary two-probe interface gives one closed F₁
declaration before any first-order caller is selected. It also instantiates
back to the full original Fω declaration. -/
theorem uniform {v : Fin 14 → Ty} {outer : List Kind}
    (src : HasType [] [] (F1.Q010.numeral 1) (quantify outer (body v))) :
    ∃ p, F1.HasType [] [] (F1.Q010.numeral 1) p ∧
      HasType [] [p] (.var 0) (quantify outer (body v)) ∧
      ∀ {d t}, F1.FirstContext d → F1.HasKind d t .star →
        HasType d [quantify outer (body v)] (.var 0) t → F1.HasType d [p] (.var 0) t := by
  have opened := open_prefix src
  have kv := arguments_kind (LocalKinding.proper opened)
  obtain ⟨g,y,kg,ky,ac,bd,px,qz⟩ := BinaryProbes.observations opened
  let row (i : Fin 14) := ProperCode.encode (kv i)
  let cg := ProperCode.operator (n := 2) kg
  let cy := ProperCode.operator (n := 2) ky
  have matchAt (i j k l : Fin 14)
      (cv : Conv (BinaryProbes.eval g (v i,v j)) (BinaryProbes.eval y (v k,v l))) :
      cg.bind (inputs row i j) = cy.bind (inputs row k l) :=
    (pair_call kv kg i j).trans
      (((ProperCode.encode_iff _ _).mpr cv).trans (pair_call kv ky k l).symm)
  have resultAt (i j k : Fin 14) (cv : Conv (BinaryProbes.eval g (v i,v j)) (v k)) :
      cg.bind (inputs row i j) = row k :=
    (pair_call kv kg i j).trans ((ProperCode.encode_iff _ _).mpr cv)
  apply from_codes kv row cg cy ProperCode.meaning _ (fun i => ProperCode.restore (kv i))
    (matchAt _ _ _ _ ac) (matchAt _ _ _ _ bd) (resultAt _ _ _ px) (resultAt _ _ _ qz)
  intro key mem
  rcases List.mem_append.mp mem with rows | witnesses
  · obtain ⟨_,inRows,uses⟩ := List.mem_flatMap.mp rows
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp inRows
    exact ProperCode.encode_names (kv i) key uses
  · exact (List.mem_append.mp witnesses).elim
      (ProperCode.operator_names (n := 2) kg key) (ProperCode.operator_names (n := 2) ky key)

end FrontierResearch.Lowering.BinaryLowering
