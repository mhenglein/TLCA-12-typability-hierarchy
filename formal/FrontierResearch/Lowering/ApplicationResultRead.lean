import FrontierResearch.Lowering.ApplicationInversion
import FrontierResearch.Lowering.SharedLookup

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

end FrontierResearch.Lowering.ApplicationResultRead
