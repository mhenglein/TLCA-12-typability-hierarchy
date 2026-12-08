import FrontierResearch.Lowering.FiniteClients
import FrontierResearch.Lowering.Representability
import FrontierResearch.Lowering.Shared

/-! Instantiate a computed finite shared scheme at any high source constructor
whose observed outputs have first-order representatives. Only the outputs are
tested. Neither the constructor nor its inputs have to belong to F₁. -/
namespace FrontierResearch.Lowering.FiniteInstances

open Problem5 Problem5.Omega
open FiniteClients

variable {slots : List Ty}

private theorem prefix_at (values : Fin n → Ty) (i : Fin n) :
    prefixSub (List.ofFn values) i.val = values i := by
  have h := prefixSub_map_get id (List.ofFn values) ⟨i.val, by simp⟩
  simpa using h

private theorem rename_conv (h : Conv a b) (depth : Nat) :
    Conv (renameDepth depth a) (renameDepth depth b) := by
  induction depth with
  | zero => exact h
  | succ _ ih => exact ConversionNormal.convRename ih Nat.succ

private theorem source_convert (e : Finite.SlotExpr slots)
    (hg : ∀ i, HasKind [] (slots.get i) Finite.unaryKind)
    (eq : ∀ i, Conv (.app f (slots.get i)) (values i.val)) (d : Nat) :
    Conv ((e.omega slots d).subst (liftSubN d (oneSub f))) (fill values d e) := by
  induction e generalizing d with
  | slot i =>
    change Conv (.app (liftSubN d (oneSub f) d) ((slots.get i).subst _)) (renameDepth d (values i.val))
    have head : liftSubN d (oneSub f) d = renameDepth d f := by
      simpa only [Nat.add_zero, oneSub] using liftSubN_at d (oneSub f) 0
    rw [head, Shared.closed_omega_sub (hg i)]
    have lifted := rename_conv (eq i) d
    rw [renameDepth_app, closed_renameDepth (Shared.closed_omega_sub (hg i)) d] at lifted
    exact lifted
  | arr _ _ ia ib => exact .arr (ia d) (ib d)
  | all _ ih => exact .all (ih (d + 1))

theorem componentKind (hf : HasKind [] f Finite.highKind)
    (hg : ∀ i, HasKind [] (slots.get i) Finite.unaryKind) (i : Fin slots.length) :
    HasKind [] (.app f (slots.get i)) .star := .app hf (hg i)

def output (hf : HasKind [] f Finite.highKind)
    (hg : ∀ i, HasKind [] (slots.get i) Finite.unaryKind) (i : Fin slots.length) : Ty :=
  (ConversionKeys.key (componentKind hf hg i)).val

/-- A single ordinary tuple works for all the observations of this instance
exactly when all its component normal forms pass the first-order kind check. -/
theorem table_iff (hf : HasKind [] f Finite.highKind)
    (hg : ∀ i, HasKind [] (slots.get i) Finite.unaryKind) :
    Representability.tableOK (componentKind hf hg) = true ↔
      ∃ values : Fin slots.length → Ty,
        ∀ i, F1.HasKind [] (values i) .star ∧ Conv (.app f (slots.get i)) (values i) :=
  Representability.table_iff (componentKind hf hg)

def result (e : Finite.SlotExpr slots) (hf : HasKind [] f Finite.highKind)
    (hg : ∀ i, HasKind [] (slots.get i) Finite.unaryKind) : Ty :=
  fill (prefixSub (List.ofFn (output hf hg))) 0 e

/-- Both premise typings concern the same computed scheme value m. The
conclusion eliminates each universal in its own calculus. The common result
is computed from the source inputs, with no target term typing at that result
as a premise. -/
theorem instantiate_same_term (e : Finite.SlotExpr slots)
    (hf : HasKind [] f Finite.highKind)
    (hg : ∀ i, HasKind [] (slots.get i) Finite.unaryKind)
    (ok : Representability.tableOK (componentKind hf hg) = true)
    (hs : HasType [] sourceCtx m (highScheme slots e))
    (ht : F1.HasType [] targetCtx m (lowScheme slots e)) :
    HasType [] sourceCtx m (result e hf hg) ∧
    F1.HasType [] targetCtx m (result e hf hg) := by
  have each : ∀ i, Representability.canRepresent (componentKind hf hg i) = true := by
    simpa [Representability.tableOK, List.all_eq_true, List.mem_ofFn] using ok
  have kinds (i) : F1.HasKind [] (output hf hg i) .star := by
    simpa only [Representability.canRepresent, decide_eq_true_eq, Representability.infer_iff, output]
      using each i
  let tuple := List.ofFn (output hf hg)
  have components : ∀ t ∈ tuple, F1.HasKind [] t .star := by
    intro t ht
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ht
    exact kinds i
  have target := closeSlots_inst ht tuple (by simp [tuple]) components
  have typed : F1.HasType [] targetCtx m (result e hf hg) := by
    change F1.HasType [] targetCtx m (fill (prefixSub tuple) 0 e)
    exact first_subst_fill_at e (prefixSub tuple) 0 ▸ target
  have conv : Conv (instantiate (e.omega slots 0) f) (result e hf hg) := by
    apply source_convert e hg (values := prefixSub tuple) (d := 0)
    intro i
    simp only [tuple, prefix_at]
    exact (ConversionKeys.key (componentKind hf hg i)).property.2
  exact ⟨.conv (.inst hs hf) conv (F1.Embedding.hasKind_embed (F1.Boundary.typing_is_proper typed)), typed⟩

/-! A control where the observed input itself has no convertible F₁ representative. -/

private def hardInput : Ty := .abs .star Representability.quantified

private theorem unit_kind : F1.HasKind d Rigid.unitTy .star := .all (.arr (.var rfl) (.var rfl))

private theorem hard_kind (d : List Kind) : HasKind d hardInput Finite.unaryKind := by
  have h : HasKind (Rigid.high :: .star :: d) (.app (.var 0) Conversion.identity) .star :=
    .app (.var rfl) (.abs (.var rfl))
  exact .abs (.all (.arr h h))

theorem input_has_no_representative :
    ¬ ∃ r, F1.HasKind [] r Finite.unaryKind ∧ Conv hardInput r := by
  rintro ⟨r, kr, eq⟩
  apply Representability.no_component_representative
  refine ⟨.app r Rigid.unitTy, .app kr unit_kind, ?_⟩
  have old : Conv Representability.component Representability.quantified := .beta
  have same : Conv (.app hardInput Rigid.unitTy) Representability.quantified := .beta
  exact old.trans (same.sym.trans (.app eq .refl))

/-- The high function has a higher-order redex in its body. Its result is U
even if the input constructor mentions an essential order-two quantifier. -/
private def erase : Ty := .abs Finite.unaryKind
  (.app (.abs Finite.highKind Rigid.unitTy)
    (.abs Finite.unaryKind (.app (.var 1) Rigid.unitTy)))

private theorem erase_kind : HasKind [] erase Finite.highKind :=
  .abs (.app (.abs (F1.Embedding.hasKind_embed unit_kind))
    (.abs (.app (.var rfl) (F1.Embedding.hasKind_embed unit_kind))))

private theorem erased (g : Ty) : Conv (.app erase g) Rigid.unitTy := .trans .beta .beta

private def identityBody : Finite.SlotExpr [hardInput] := .arr (.slot 0) (.slot 0)
private theorem input_kind (i : Fin [hardInput].length) :
    HasKind [] ([hardInput].get i) Finite.unaryKind := by
  have hi : i = 0 := by apply Fin.ext; exact Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ i.isLt)
  subst i
  exact hard_kind []

theorem accepted_control : Representability.tableOK (componentKind erase_kind input_kind) = true :=
  (table_iff erase_kind input_kind).mpr ⟨fun _ => Rigid.unitTy, fun i => ⟨unit_kind, erased ([hardInput].get i)⟩⟩

/-- Actual elimination at the pure identity term despite an observed input
which cannot be represented in F₁, even up to conversion. -/
theorem control_typings :
    HasType [] [] Term.identity (result identityBody erase_kind input_kind) ∧
    F1.HasType [] [] Term.identity (result identityBody erase_kind input_kind) := by
  have leaf : HasKind [Finite.highKind] (.app (.var 0) hardInput) .star :=
    .app (.var rfl) (hard_kind _)
  have hs : HasType [] [] Term.identity (highScheme [hardInput] identityBody) :=
    .gen (.lam leaf (.var rfl leaf))
  exact instantiate_same_term identityBody erase_kind input_kind accepted_control hs F1.polymorphicIdentity

#guard !Representability.canRepresent (hard_kind [])
#guard Representability.tableOK (componentKind erase_kind input_kind)
#guard result identityBody erase_kind input_kind == .arr Rigid.unitTy Rigid.unitTy

/-- The two-column witness abstracts over a parameter of type ∀Y X. X → Y.
Producing a closed argument at that translated type would allow its application
to the identity to inhabit any closed proper type. -/
theorem target_scheme_obligation (ht : F1.HasKind [] t .star)
    (hm : F1.HasType [] [] m (lowScheme twoObservations twoObservationExpr)) :
    F1.HasType [] [] (.app m Term.identity) t := by
  change F1.HasType [] [] m (.all .star (.all .star (.arr (.var 0) (.var 1)))) at hm
  have h := F1.HasType.inst (F1.HasType.inst hm ht) unit_kind
  simp only [instantiate, Ty.subst, liftSub, ConversionCore.tySR, ConversionCore.tyIdentity] at h
  exact .app h F1.polymorphicIdentity

end FrontierResearch.Lowering.FiniteInstances
