import FrontierResearch.Lowering.ApplicationInversion
import FrontierResearch.Lowering.SharedLookup
import FrontierResearch.Lowering.BinderMaps
import FrontierResearch.Lowering.IdentityDomainClass

/-! Invert an application while retaining the type operations performed on
its result. A visible arrow cannot be a final type generalization. -/
namespace FrontierResearch.Lowering.ApplicationResultRead

open Problem5 Problem5.Omega LocalSubstitution FiniteClients NormalInversion

private inductive View (f x : Term) : List Kind → List Ty → Ty → Prop where
  | core (op : HasType d g f (.arr a b)) (arg : HasType d g x a)
      (read : HasType d [b] (.var 0) t) : View f x d g t
  | all (inner : View f x (q :: d) (g.map (Ty.rename Nat.succ)) b) :
      View f x d g (.all q b)

private theorem View.transport (h : View f x d g t) (hs : Valid d e s) :
    View f x e (g.map (Ty.subst s)) (t.subst s) := by
  induction h generalizing e s with
  | core op arg read =>
    apply View.core (PointwiseSource.substitute_types op hs) (PointwiseSource.substitute_types arg hs)
    simpa only [List.map_cons, List.map_nil] using PointwiseSource.substitute_types read hs
  | all inner ih =>
    apply View.all
    rw [← shift_ctx]
    exact ih (lift_valid hs)

private abbrev Reach d g f x t := ∃ z, View f x d g z ∧ Conv z t

private theorem consume (prior : Reach d g f x (.all k b))
    (kb : HasKind d (.all k b) .star) (ka : HasKind d a k) :
    Reach d g f x (instantiate b a) := by
  obtain ⟨_,view,eq⟩ := prior
  cases view with
  | core op arg read =>
    exact ⟨_,.core op arg (.inst (.conv read eq kb) ka),.refl⟩
  | all inner =>
    obtain ⟨rfl,bodies⟩ := all_parts eq
    have h := inner.transport (single_valid ka)
    rw [reopen] at h
    exact ⟨_,h,LocalKinding.inst_congr bodies .refl⟩

private theorem split (h : ApplicationInversion.ApplicationView f x d g t) : Reach d g f x t := by
  induction h with
  | apply op arg =>
    have kb := LocalKinding.proper (HasType.app op arg)
    exact ⟨_,.core op arg (.var rfl kb),.refl⟩
  | gen inner ih =>
    obtain ⟨_,view,eq⟩ := ih
    exact ⟨_,.all view,.all eq⟩
  | inst inner ka ih => exact consume ih (LocalKinding.proper inner.typing) ka
  | conv inner cv kt ih =>
    obtain ⟨_,view,eq⟩ := ih
    exact ⟨_,view,eq.trans cv⟩

/-- At a result which cannot convert to a universal, the application can
be split in the *original* contexts. Both children use one argument type;
a variable at the core result carries exactly the remaining type operations. -/
theorem at_nonuniversal (plain : ∀ q u, ¬ Conv t (.all q u)) :
    HasType d g (.app f x) t ↔
      ∃ a b, HasType d g f (.arr a b) ∧ HasType d g x a ∧ HasType d [b] (.var 0) t := by
  constructor
  · intro source
    obtain ⟨_,view,eq⟩ := split (ApplicationInversion.application_iff.mp source)
    cases view with
    | core op arg read => exact ⟨_,_,op,arg,.conv read eq (LocalKinding.proper source)⟩
    | all inner => exact (plain _ _ eq.sym).elim
  · rintro ⟨a,b,op,arg,read⟩
    exact SharedLookup.applyUse (LookupNormalForm.of_hasType read rfl rfl) (.app op arg)

theorem at_arrow :
    HasType d g (.app f x) (.arr u v) ↔
      ∃ a b, HasType d g f (.arr a b) ∧ HasType d g x a ∧
        HasType d [b] (.var 0) (.arr u v) :=
  at_nonuniversal (fun _ _ eq => arrow_not_all eq)


/-- Every proper result type has a normal outer universal prefix. Opening
exactly that prefix reduces typability of the *same* application to three
judgments. The contexts of its children depend only on that prefix and
the original assumptions. No arbitrary context is guessed. -/
theorem at_any_result (kt : HasKind d t .star) :
    ∃ qs body, Conv t (OpenObservations.quantify qs body) ∧
      HasKind (qs ++ d) body .star ∧ ConversionNormal.BetaNormal body ∧
      IdentityDomain.NoUniversal body ∧
      (HasType d g (.app f x) t ↔ ∃ a b,
        HasType (qs ++ d) (g.map (renameDepth qs.length)) f (.arr a b) ∧
        HasType (qs ++ d) (g.map (renameDepth qs.length)) x a ∧
        HasType (qs ++ d) [b] (.var 0) body) := by
  let nf := ConversionKeys.key kt
  obtain ⟨qs,body,shape,kBody,normal,noAll⟩ := IdentityDomainClass.strip
    (LocalKinding.key_kind kt) nf.property.1
  have eq : Conv t (OpenObservations.quantify qs body) := shape ▸ nf.property.2
  refine ⟨qs,body,eq,kBody,normal,noAll,?_,?_⟩
  · intro h
    have kq := BinderMaps.quant_omega kBody
    exact (at_nonuniversal noAll).mp (IdentityDomainPrefix.open_under (.conv h eq kq))
  · intro h
    have opened := (at_nonuniversal noAll).mpr h
    exact .conv (IdentityDomain.generalize_prefix_omega opened) eq.sym kt


private theorem View.inputs (h : View f x d g t) :
    ∃ a b, HasType d g f (.arr a b) ∧ HasType d g x a := by
  induction h with
  | core op arg _ => exact ⟨_,_,op,arg⟩
  | @all q d g _ _ ih =>
    obtain ⟨a,b,op,arg⟩ := ih
    have ku : F1.HasKind [] Rigid.unitTy .star := .all (.arr (.var rfl) (.var rfl))
    have fill := LookupHeads.constantAt_kind (d := d) q ku
    have op' := PointwiseSource.substitute_types op (single_valid fill)
    have arg' := PointwiseSource.substitute_types arg (single_valid fill)
    rw [reopen] at op' arg'
    exact ⟨_,_,op',arg'⟩

/-- Ignoring the result operations, the two children always meet in the
original contexts, even when the final result has a universal at its head. -/
theorem operands (h : HasType d g (.app f x) t) :
    ∃ a b, HasType d g f (.arr a b) ∧ HasType d g x a := by
  obtain ⟨_,view,_⟩ := split (ApplicationInversion.application_iff.mp h)
  exact view.inputs

end FrontierResearch.Lowering.ApplicationResultRead
