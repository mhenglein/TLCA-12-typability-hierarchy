import FrontierResearch.Lowering.DependentExtraction

/-! The generic declaration for the identity can recover an argument template
and a result-dependent input with arbitrary Fω syntax. -/
namespace FrontierResearch.Lowering.IdentitySourceSchemas

open Problem5 Problem5.Omega ConversionCore FiniteClients OpenObservations
open DependentExtraction

/-- A single generic source can be specialized at arbitrary type expressions
b(G) and w(Y), including expressions containing higher-order syntax. -/
theorem specialize (kb : HasKind (κ :: d) b .star) (kw : HasKind (δ :: d) w κ) :
    HasType d [source δ κ] (.var 0) (request δ κ b w) := by
  let j := Ty.abs δ w
  let h := Ty.abs κ b
  let core := Ty.arr (.all κ (.app (.var 1) (.var 0)))
    (.all δ (.app (.var 1) (.app (.var 2) (.var 0))))
  have base := HasType.var (d := d) (g := [source δ κ]) (i := 0) rfl (ProducersSyntax.omega_closed (LocalKinding.proper (source_identity δ κ)))
  have inst := HasType.inst (HasType.inst base (HasKind.abs kw)) (HasKind.abs kb)
  change HasType d [source δ κ] (.var 0) (instantiate (core.subst (liftSub (prefixSub [j]))) h) at inst
  rw [instantiate_prefix] at inst
  have lifted : HasKind (κ :: δ :: d) (b.rename (upRen Nat.succ)) .star := by
    apply ProducersSyntax.omega_rename kb
    intro i _ hi
    cases i <;> exact hi
  apply HasType.conv inst _ (.arr (.all kb) (.all (LocalKinding.kind_inst lifted kw)))
  have fresh (q : Kind) (t : Ty) : Conv (.app ((Ty.abs q t).rename Nat.succ) (.var 0)) t := by
    simpa only [Ty.rename, PointwiseCarrier.instantiate_fresh] using
      (Conv.beta (k := q) (b := t.rename (upRen Nat.succ)) (a := .var 0))
  exact .arr (.all (fresh κ b)) (.all ((Conv.app .refl (fresh δ w)).trans .beta))

/-- The original prefix can contain any kinds. Closing it after making the
generic lookup preserves the same variable declaration. -/
theorem recover (kb : HasKind (κ :: ks) b .star) (kw : HasKind (δ :: ks) w κ) :
    HasType [] [source δ κ] (.var 0) (quantify ks (request δ κ b w)) :=
  close_over (LocalKinding.proper (source_identity δ κ)) (specialize kb kw)


end FrontierResearch.Lowering.IdentitySourceSchemas
