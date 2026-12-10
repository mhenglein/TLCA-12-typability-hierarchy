import FrontierResearch.Lowering.ProofAlgebra
import FrontierResearch.Lowering.ObserverFamily
import FrontierResearch.Lowering.PointwiseSource

/-! Read an arbitrary arrow expression after instantiating one observer.
The final proof supplies the reader from the finite input trees. -/
namespace FrontierResearch.Lowering.SchemeObservation

open Problem5 Problem5.Omega ObserverPairs LocalColumns ProofAlgebra
open FiniteClients (prefixSub instantiate_prefix)

def inputs (g : Fin n → Ty) (i : Fin n) : Ty := .app (.var 0) (g i)

def source (g : Fin n → Ty) (e : Ty) : Ty :=
  .all Finite.highKind (e.subst (atIndex (inputs g)))

def independent (n : Nat) (e : Ty) : Ty := Finite.closeSlots n e

private theorem bound_of_lookup (h : (List.replicate n Kind.star)[i]? = some k) : i < n := by
  obtain ⟨hi, _⟩ := List.getElem?_eq_some_iff.mp h
  simpa using hi

theorem fill_kind (he : HasKind (List.replicate n .star) e .star)
    {answers : Fin n → Ty} (hk : ∀ i, HasKind d (answers i) .star) :
    HasKind d (e.subst (atIndex answers)) .star := by
  apply LocalKinding.kind_subst he
  intro j k look
  have hj := bound_of_lookup look
  simp only [List.getElem?_replicate, if_pos hj, Option.some.injEq] at look
  subst k
  simpa only [atIndex_eq answers (⟨j, hj⟩ : Fin n)] using hk ⟨j, hj⟩

theorem inputs_kind {g : Fin n → Ty} (hg : ∀ i, HasKind [] (g i) Finite.unaryKind)
    (i : Fin n) : HasKind [Finite.highKind] (inputs g i) .star :=
  .app (.var rfl) (ProducersSyntax.omega_closed (hg i))

private theorem fill_vars (oe : Ordinary e) (he : HasKind (List.replicate n .star) e .star) :
    e.subst (atIndex (fun i : Fin n => Ty.var i.val)) = e := by
  induction oe with
  | @var j =>
    cases he with
    | var look => exact atIndex_eq _ (⟨j, bound_of_lookup look⟩ : Fin n)
  | arr l r il ir =>
    cases he with
    | arr hl hr => simp only [Ty.subst, il hl, ir hr]

theorem generalize_slots {n : Nat} (h : HasType (List.replicate n .star) [] m b) :
    HasType [] [] m (independent n b) := by
  induction n generalizing b with
  | zero => exact h
  | succ n ih =>
    apply ih (b := .all .star b)
    apply HasType.gen (g := [])
    simpa only [List.replicate_succ, List.map_nil] using h

/-- Instantiate the proper slots at arbitrary well-kinded Fω types. -/
theorem instantiate_slots {args : List Ty} (h : HasType d ctx m (independent args.length e))
    (hk : ∀ x ∈ args, HasKind d x .star) : HasType d ctx m (e.subst (prefixSub args)) := by
  induction args generalizing e with
  | nil => simpa [independent, Finite.closeSlots, prefixSub, ConversionCore.tyIdentity] using h
  | cons x xs ih =>
    have tail := ih (e := .all .star e) h (fun y hy => hk y (.tail _ hy))
    have one := HasType.inst tail (hk x (.head _))
    change HasType d ctx m (instantiate (e.subst (liftSub (prefixSub xs))) x) at one
    rwa [instantiate_prefix] at one

/-- A closed independent scheme specializes back to the observed scheme in
arbitrary kind and term contexts. Inputs may repeat or contain redexes. -/
theorem specialize_in {g : Fin n → Ty} (hg : ∀ i, HasKind [] (g i) Finite.unaryKind)
    (kp : HasKind [] (independent n e) .star)
    (h : HasType d ctx m (independent n e)) : HasType d ctx m (source g e) := by
  have closed := Shared.closed_omega_sub kp (fun i => Ty.var (Nat.succ i))
  have weak := PointwiseSource.under_binder h Finite.highKind
  rw [← ConversionNormal.substVarRename, closed] at weak
  apply HasType.gen (g := ctx)
  apply instantiate_slots (args := List.ofFn (inputs g))
  · simpa using weak
  · intro x hx
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
    exact HasKind.app (.var rfl) (ProducersSyntax.omega_closed (hg i))

theorem specialize {g : Fin n → Ty} (hg : ∀ i, HasKind [] (g i) Finite.unaryKind)
    (h : HasType [] [] m (independent n e)) : HasType [] [] m (source g e) :=
  specialize_in hg (LocalKinding.proper h) h

private theorem read_body (a : Algebra) {g answers : Fin n → Ty}
    (pre : ∀ i, HasKind [] (tr a (g i)) (lift a Finite.unaryKind))
    (hits : ∀ i, Conv (.app a.view (.app reader (tr a (g i)))) (answers i))
    (oe : Ordinary e) (he : HasKind (List.replicate n .star) e .star) :
    Conv (instantiate (visible a (e.subst (atIndex (inputs g)))) reader)
      (e.subst (atIndex answers)) := by
  induction oe with
  | @var j =>
    cases he with
    | var look =>
      let i : Fin n := ⟨j, bound_of_lookup look⟩
      change Conv (instantiate (visible a (atIndex (inputs g) i.val)) reader) (atIndex answers i.val)
      rw [atIndex_eq, atIndex_eq]
      simpa only [inputs, visible, tr, instantiate, Ty.subst, Shared.closed_omega_sub a.view_kind,
        Shared.closed_omega_sub (pre i)] using hits i
  | arr l r il ir =>
    cases he with
    | arr hl hr =>
      apply Conv.trans (Rigid.raw_sub (a.view_arrow _ _) (FiniteClients.oneSub reader))
      exact .arr (il hl) (ir hr)

/-- Open the translated universal at one reader. No target judgment
about the program is assumed beyond the interpretation of its source proof. -/
theorem read_scheme (a : Algebra) {g answers : Fin n → Ty} (oe : Ordinary e)
    (he : HasKind (List.replicate n .star) e .star)
    (pre : ∀ i, HasKind [] (tr a (g i)) (lift a Finite.unaryKind))
    (bodyKind : HasKind (lift a Finite.highKind :: d)
      (visible a (e.subst (atIndex (inputs g)))) .star)
    (inputKind : HasKind d reader (lift a Finite.highKind))
    (answerKind : ∀ i, HasKind d (answers i) .star)
    (hits : ∀ i, Conv (.app a.view (.app reader (tr a (g i)))) (answers i))
    (h : HasType d [] m (visible a (source g e))) :
    HasType d [] m (e.subst (atIndex answers)) := by
  have gen := HasType.conv h (a.view_box _) (HasKind.all bodyKind)
  exact .conv (.inst gen inputKind) (read_body a pre hits oe he) (fill_kind he answerKind)

theorem close_independent (oe : Ordinary e) (he : HasKind (List.replicate n .star) e .star)
    (h : HasType (List.replicate n .star) [] m (e.subst (atIndex (fun i : Fin n => Ty.var i.val)))) :
    HasType [] [] m (independent n e) :=
  generalize_slots ((fill_vars oe he) ▸ h)

/-- Open a closed independent scheme at its own fresh proper variables. -/
theorem open_independent (oe : Ordinary e) (he : HasKind (List.replicate n .star) e .star)
    (h : HasType [] [] m (independent n e)) : HasType (List.replicate n .star) [] m e := by
  let vs := fun i : Fin n => Ty.var i.val
  have lift := PointwiseSource.substitute_types (e := List.replicate n Kind.star) (s := Ty.var)
    h (fun {_ _} look => by simp at look)
  simp only [ConversionCore.tyIdentity, List.map_nil] at lift
  have opened := instantiate_slots (args := List.ofFn vs) (e := e)
    (by simpa using lift) (by
      intro v hv
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hv
      exact HasKind.var (by simp [i.isLt]))
  exact fill_vars oe he ▸ opened

end FrontierResearch.Lowering.SchemeObservation
