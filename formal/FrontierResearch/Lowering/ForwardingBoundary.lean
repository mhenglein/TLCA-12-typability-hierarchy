import FrontierResearch.Lowering.ComputedReplacementExample

/-! A computed use that reduces to z can be restored at every choice of the
type of z if it can be typed once at a fresh proper variable. Inferring this
certificate for arbitrary erasing computations contains the whole problem. -/
namespace FrontierResearch.Lowering.ForwardingBoundary
open Problem5 Problem5.Omega ExactLookup
open FixedResultReduction

/-- Test uniform forwarding at one fresh atom. The certificate is
independent of the original higher-order declaration and of its replacement. -/
theorem fresh_iff (m : Term) :
    F1.HasType [.star] [.var 0] m (.var 0) ↔
      ∀ (d : List Kind) (p : Ty), F1.HasKind d p .star → F1.HasType d [p] m p := by
  constructor
  · intro h d p kp
    have replace := F1Abstraction.type_subst (e := d) (s := fun _ => p) h (by
      intro i k look first
      cases i with
      | zero => cases look; exact kp
      | succ j => simp at look)
    exact replace
  · intro all
    exact all [.star] (.var 0) (.var rfl)

/-- The consumer may duplicate or erase a variable internally. The original
term proof and beta path come from Fω. The one fresh-atom certificate supplies
the unreduced expression at P for all calls. -/
theorem forwarding (path : Subject.Steps m (.var 0))
    (atom : F1.HasType [.star] [.var 0] m (.var 0))
    (kp : F1.HasKind [] p .star) (back : HasType [] [p] (.var 0) a)
    (use : HasType d [a] m t) : Ordinary d [p] m t := by
  have wf : ∀ x ∈ [a], HasKind d x .star := by
    intro x hx
    obtain rfl := List.mem_singleton.mp hx
    exact ProducersSyntax.omega_closed (LocalKinding.proper back)
  exact ComputedReplacement.replay_at_declaration path wf kp back rfl
    (LocalReduction.embed ((fresh_iff _).mp atom d p (Shared.closed_kind kp))) use

/-- A closed term of type U is an interface for an arbitrary caller type.
When the wrapper reduces to I, its call on any marked index can be replayed. -/
theorem wrapper (value : F1.HasType [] [] w Rigid.unitTy) (reduces : Subject.Steps w Term.identity)
    (wf : ∀ x ∈ g, HasKind d x .star) (kp : F1.HasKind [] p .star) (back : HasType [] [p] (.var 0) a)
    (old : g[i]? = some a) (fresh : e[i]? = some p) (use : HasType d g (.app w (.var i)) t) :
    Ordinary d e (.app w (.var i)) t := by
  have lift {w n : Term} (h : Subject.Steps w n) : Subject.Steps (.app w (.var i)) (.app n (.var i)) := by
    induction h with
    | refl => exact .refl _
    | cons s _ ih => exact .cons (.left s) ih
  have path : Subject.Steps (.app w (.var i)) (.var i) := (lift reduces).trans (.cons (.beta _ _) (.refl _))
  have atP : F1.HasKind d p .star := Shared.closed_kind kp
  have f : F1.HasType d e w (.arr p p) := .inst (IdentityClientTraces.closed_in value) atP
  exact ComputedReplacement.replay_at_declaration path wf kp back old
    (LocalReduction.embed (.app f (.var fresh atP))) use

/-- The duplicated computation rejected by the single-use algorithm has a
fresh-atom certificate and serves the same non-first-order source request. -/
theorem nonlinear_program :
    Ordinary [] [] (.app (.lam ComputedReplacementExample.duplicated) Term.kestrel)
      (instantiate (.arr Rigid.unitTy (.arr (.app (.var 0) Conversion.identity) Rigid.unitTy))
        (.abs Rigid.unary Representability.quantified)) := by
  have kx : F1.HasKind [.star] (.var 0) .star := .var rfl
  have kf := F1.HasKind.arr kx kx
  have f := F1.HasType.var (i := 0) (g := [(.arr (.var 0) (.var 0)),.var 0]) rfl kf
  have x := F1.HasType.var (i := 1) (g := [(.arr (.var 0) (.var 0)),.var 0]) rfl kx
  have atom : F1.HasType [.star] [.var 0] ComputedReplacementExample.duplicated (.var 0) :=
    .app (.lam kf (.app f (.app f x))) (.lam kx (.var rfl kx))
  have s := ReplacementConsumerExample.supplies
  exact ReplacementConsumer.reassemble s.1 (forwarding ComputedReplacementExample.duplicated_reduces atom
    (F1.Boundary.typing_is_proper s.1) s.2 ComputedReplacementExample.nonlinear.typing)

/-- The wrapper λz.(λy.z) u discards its closed payload and returns z. -/
def discard (u : Term) : Term := .lam (.app (.lam (.var 1)) u)

theorem discard_steps (u : Term) : Subject.Steps (discard u) Term.identity :=
  .cons (.lam (.beta _ _)) (.refl _)

private theorem omega_under (h : HasType [] [] u a) : HasType d g u a := by
  have loose := PointwiseSource.substitute_types (e := d) (s := Ty.var) h (by intro i k look; simp at look)
  have base : HasType d [] u a := by simpa only [List.map_nil,ConversionCore.tyIdentity] using loose
  simpa only [Subject.rename_id] using SpliceOmega.typing_rename base id (g' := g) (by simp)

theorem discard_source (h : HasType [] [] u a) : HasType [] [] (discard u) Rigid.unitTy := by
  have kx : HasKind [.star] (.var 0) .star := .var rfl
  exact .gen (.lam kx (.app (.lam (ProducersSyntax.omega_closed (LocalKinding.proper h))
    (.var (i := 1) rfl kx)) (omega_under h)))

/-- For each closed payload, the precise certificate U exists exactly if
the payload admits some F₁ typing in any well-formed context. -/
theorem discard_iff (closed : SingleRedex.freeWidth u = 0) :
    F1.HasType [] [] (discard u) Rigid.unitTy ↔ F1.Typable u := by
  constructor
  · intro h
    exact argument_typable (body_typable (b := .app (.lam (.var 1)) u)
      (show F1.Typable (discard u) from ⟨[],[],_,trivial,by simp,h⟩))
  · intro h
    obtain ⟨a,hu⟩ := FixedOperator.closed_first h closed
    have kx : F1.HasKind [.star] (.var 0) .star := .var rfl
    exact .gen (.lam kx (.app (.lam (Shared.closed_kind (F1.Boundary.typing_is_proper hu))
      (.var (i := 1) rfl kx)) (IdentityClientTraces.closed_in hu)))

/-- Even this one explicit family of wrappers yields a reformulation of
the full open-term collapse question, with a prescribed first-order type U. -/
theorem collapse_iff_discard :
    (∀ m, Omega.Typable m → F1.Typable m) ↔
      (∀ {u a}, HasType [] [] u a → F1.HasType [] [] (discard u) Rigid.unitTy) := by
  constructor
  · intro all u a h
    apply (discard_iff (Nat.eq_zero_of_le_zero (SingleRedex.source_scope h))).mpr
    exact all u ⟨[],[],a,by simp,h⟩
  · intro cert
    apply FixedOperator.collapse_iff_canonical.mpr
    intro u a h
    have closed := Nat.eq_zero_of_le_zero (SingleRedex.source_scope h)
    exact (FixedOperator.canonical_first_iff closed).mpr ((discard_iff closed).mp (cert h))

end FrontierResearch.Lowering.ForwardingBoundary
