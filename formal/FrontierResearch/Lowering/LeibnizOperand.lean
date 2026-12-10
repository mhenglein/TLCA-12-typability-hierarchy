import FrontierResearch.Lowering.IndependentProbes
import FrontierResearch.Lowering.SpliceOmega

/-! Closed terms at the independently quantified operand ∀Y. Y C → Y D. -/
namespace FrontierResearch.Lowering.LeibnizOperand
open Problem5 Problem5.Omega
open ConstantConstructorJoin (arg pair)
open SingleRedex (redexes)

/-- Choosing Y Z = Z → Z makes both variable declarations plain arrows.
Arrow lookup then detects the equality of C and D, even in an open kind context. -/
theorem identity_iff (hc : HasKind ctx c .star) (hd : HasKind ctx d .star) :
    HasType ctx [] Term.identity (arg c d) ↔ Conv c d := by
  constructor
  · intro id
    let dup := Ty.abs .star (.arr (.var 0) (.var 0))
    have inst := HasType.inst id (show HasKind ctx dup Rigid.unary from .abs (.arr (.var rfl) (.var rfl)))
    have atPair : instantiate (pair c d) dup = .arr (.app dup c) (.app dup d) := by
      change Ty.arr (.app dup ((c.rename Nat.succ).subst (FiniteClients.oneSub dup)))
        (.app dup ((d.rename Nat.succ).subst (FiniteClients.oneSub dup))) = _
      rw [StateTransition.drop_rename, StateTransition.drop_rename]
    change HasType ctx [] Term.identity (instantiate (pair c d) dup) at inst
    rw [atPair] at inst
    have sq : HasType ctx [] Term.identity (.arr (.arr c c) (.arr d d)) :=
      .conv inst (.arr .beta .beta) (.arr (.arr hc hc) (.arr hd hd))
    have lookup := IdentityLookup.body_lookup sq (by simp) (.arr hc hc) (.arr hd hd)
    exact (RigidAtoms.conv_arr_parts (SharedLookupExamples.arrow_lookup lookup)).1
  · intro equal
    have hY : HasKind (Rigid.unary :: ctx) (.var 0) Rigid.unary := .var rfl
    have kc := HasKind.app hY (ProducersSyntax.omega_rename (r := Nat.succ) hc (fun h => h))
    have kd := HasKind.app hY (ProducersSyntax.omega_rename (r := Nat.succ) hd (fun h => h))
    exact .gen (.lam kc (.conv (.var (i := 0) rfl kc)
      (.app .refl (ConversionNormal.convRename equal Nat.succ)) kd))

/-- Every closed subject at this operand type also has the closed polymorphic
identity type. This derivation applies regardless of whether it has any redex. -/
theorem at_identity_type (source : HasType ctx [] m (arg c d)) :
    HasType [] [] m Rigid.unitTy := by
  let fill (i : Nat) := LookupHeads.constantAt (ctx[i]?.getD .star) Rigid.unitTy
  have env : LocalSubstitution.Valid ctx [.star] fill := by
    intro i k h
    simp only [fill, h, Option.getD_some]
    exact LookupHeads.constantAt_kind k (show F1.HasKind [] Rigid.unitTy .star from
      .all (.arr (.var rfl) (.var rfl)))
  have typed := PointwiseSource.substitute_types source env
  let constX := Ty.abs .star (.var 1)
  have kc : HasKind [.star] constX Rigid.unary := .abs (.var rfl)
  have used := HasType.inst typed kc
  exact .gen (.conv used (.arr .beta .beta) (.arr (.var rfl) (.var rfl)))

/-- The only β-normal closed inhabitant is identity. Its existence is
equivalent to conversion of the two proper input types. -/
theorem normal_iff (hc : HasKind ctx c .star) (hd : HasKind ctx d .star) (normal : redexes m = 0) :
    HasType ctx [] m (arg c d) ↔ m = Term.identity ∧ Conv c d := by
  constructor
  · intro source
    have em := NormalProducer.normal_at_identity (at_identity_type source) normal
    exact ⟨em,(identity_iff hc hd).mp (em ▸ source)⟩
  · rintro ⟨rfl,eq⟩
    exact (identity_iff hc hd).mpr eq

/-- The same necessary equality holds when the supplied term comes with
a finite reduction to a β-normal term. -/
theorem of_normal_reduct (source : HasType ctx [] m (arg c d)) (hc : HasKind ctx c .star)
    (hd : HasKind ctx d .star) (steps : Subject.Steps m n) (normal : redexes n = 0) :
    n = Term.identity ∧ Conv c d :=
  (normal_iff hc hd normal).mp (SpliceOmega.typing_steps source (by simp) steps)

end FrontierResearch.Lowering.LeibnizOperand
