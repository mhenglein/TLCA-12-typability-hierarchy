import FrontierResearch.Lowering.LocalClasses
import FrontierResearch.Lowering.Finite

/-! Distinct observations can receive distinct projected types. A finite
scheme can thus be eliminated at any high constructor, even when a component
has no β-convertible first-order representative. -/
namespace FrontierResearch.Lowering.LocalColumns

open Problem5 Problem5.Omega LocalKinding LocalProjection OmegaTrace
open FiniteClients
open Finite (SlotExpr)
open ProducersSyntax (omega_rename)

private def under (d : List Kind) : Nat → List Kind
  | 0 => d
  | n+1 => .star :: under d n

private theorem lift_kind (h : HasKind d t k) (n : Nat) :
    HasKind (under d n) (renameDepth n t) k := by
  induction n with
  | zero => exact h
  | succ n ih => exact omega_rename ih (fun {_ _} hv => hv)

private theorem project_lift (h : HasKind d t k) (n : Nat) :
    project (lift_kind h n) = renameDepth n (project h) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change project (omega_rename (lift_kind h n) (e := .star :: under d n)
      (r := Nat.succ) (fun {_ _} hv => hv)) = _
    rw [project_rename (lift_kind h n) (e := .star :: under d n) (r := Nat.succ) (fun {_ _} hv => hv), ih]
    rfl

private def atIndex (v : Fin n → Ty) := prefixSub (List.ofFn v)

private theorem atIndex_eq (v : Fin n → Ty) (i : Fin n) : atIndex v i.val = v i := by
  have eq := prefixSub_map_get id (List.ofFn v) ⟨i.val, by simp⟩
  simpa [atIndex] using eq

private theorem filled_kind {slots : List Ty} (v : Fin slots.length → Ty)
    (hv : ∀ i, HasKind d (v i) .star) (n : Nat) (e : SlotExpr slots) :
    HasKind (under d n) (fill (atIndex v) n e) .star := by
  induction e generalizing n with
  | slot i =>
    simp only [fill, atIndex_eq v i]
    exact lift_kind (hv i) n
  | arr _ _ ia ib => exact .arr (ia n) (ib n)
  | all _ ih => exact .all (ih (n+1))

private theorem project_filled {slots : List Ty} (v : Fin slots.length → Ty)
    (hv : ∀ i, HasKind d (v i) .star) (n : Nat) (e : SlotExpr slots) :
    project (filled_kind v hv n e) = fill (atIndex (fun i => project (hv i))) n e := by
  induction e generalizing n with
  | slot i =>
    let term := atIndex v i.val
    have ht : HasKind d term .star := by
      dsimp only [term]
      rw [atIndex_eq v i]
      exact hv i
    change project (lift_kind ht n) = renameDepth n (atIndex _ i.val)
    rw [project_lift ht, atIndex_eq _ i]
    have eq := project_conv ht (hv i) (by dsimp only [term]; rw [atIndex_eq v i]; exact .refl)
    rw [eq]
  | arr a b ia ib =>
    change project (HasKind.arr (filled_kind v hv n a) (filled_kind v hv n b)) = .arr _ _
    rw [project_arr (filled_kind v hv n a) (filled_kind v hv n b), ia, ib]
  | all b ih =>
    change project (HasKind.all (filled_kind v hv (n+1) b)) = .all .star _
    rw [project_all (filled_kind v hv (n+1) b)]
    exact congrArg (Ty.all .star) (ih (n+1))

variable {slots : List Ty}

/-- The outputs of the individual columns are computed from the unrestricted
source, including when the chosen constructor contains free kind variables. -/
theorem row (hf : HasKind d f Finite.highKind) (hg : ∀ i, HasKind [] (slots.get i) Finite.unaryKind)
    (i : Fin slots.length) : HasKind d (.app f (slots.get i)) .star :=
  .app hf (ProducersSyntax.omega_closed (hg i))

theorem projected_instance (e : SlotExpr slots) (hf : HasKind d f Finite.highKind)
    (hg : ∀ i, HasKind [] (slots.get i) Finite.unaryKind)
    (hk : HasKind d (instantiate (e.omega slots 0) f) .star) :
    project hk = fill (atIndex (fun i => project (row hf hg i))) 0 e := by
  let v (i : Fin slots.length) := Ty.app f (slots.get i)
  have c : Conv (instantiate (e.omega slots 0) f) (fill (atIndex v) 0 e) := by
    apply FiniteInstances.source_convert e hg (values := atIndex v) (d := 0)
    intro i
    rw [atIndex_eq v i]
    exact .refl
  exact (project_conv hk (filled_kind v (row hf hg) 0 e) c).trans
    (project_filled v (row hf hg) 0 e)

/-- For a computed scheme, align both sides at the canonical projection of
its actual source instance. Term contexts can be nonempty. -/
theorem eliminate (e : SlotExpr slots) (hf : HasKind d f Finite.highKind)
    (hg : ∀ i, HasKind [] (slots.get i) Finite.unaryKind)
    (hs : HasType d ctx m (highScheme slots e))
    (ht : F1.HasType (d.map cut) target m (lowScheme slots e)) :
    F1.HasType (d.map cut) target m (project (proper (HasType.inst hs hf))) := by
  let vals := List.ofFn (fun i => project (row hf hg i))
  have kinds : ∀ x ∈ vals, F1.HasKind (d.map cut) x .star := by
    intro x hx
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
    exact project_kind (row hf hg i)
  have target := closeSlots_inst ht vals (by simp [vals]) kinds
  rw [projected_instance e hf hg (proper (HasType.inst hs hf))]
  exact (first_subst_fill_at e (prefixSub vals) 0) ▸ target

/-- From a subject skeleton alone, obtain both full typings for every high
instance. No representability hypothesis is imposed on its computed outputs. -/
theorem specialize (e : SlotExpr slots) (h : Finite.SlotTyping slots [] m e)
    (hg : ∀ i, F1.HasKind [] (slots.get i) Finite.unaryKind) (hf : HasKind [] f Finite.highKind) :
    ∃ hk : HasKind [] (instantiate (e.omega slots 0) f) .star,
      HasType [] [] m (instantiate (e.omega slots 0) f) ∧ F1.HasType [] [] m (project hk) := by
  obtain ⟨hs, ht⟩ := Finite.sameTermFiniteSpecialization (Finite.of_closed_kinding hg) h
  exact ⟨_, .inst hs hf, eliminate e hf (fun i => F1.Embedding.hasKind_embed (hg i)) hs ht⟩

end FrontierResearch.Lowering.LocalColumns
