import FrontierResearch.Lowering.ConstructorSource

/-! Recover the one constructor used by both sides of a quantified operator.

The input is an actual variable lookup, not a guessed factorization.  The
declaration has the shape `∀q. (left → right) → result`; a lookup at an arrow
must instantiate that same `q` once, then convert the resulting arrow and
codomain.  A leading result generalization cannot hide this instantiation:
conversion cannot change an arrow into a universal.
-/
namespace FrontierResearch.Lowering.ConstructorWitness

open Problem5 Problem5.Omega
open ConversionCore ConversionNormal NormalInversion LookupNormalForm

/-- A quantified operator whose body is an arrow from `left` to `right`.

`left`, `right`, and `result` are written under the binder for `q`; they may
contain arbitrary Ω syntax and references to the surrounding kind context.
-/
def operator (q : Kind) (left right result : Ty) : Ty :=
  .all q (.arr (.arr left right) result)

/-- Conversion between ordinary arrows converts their domains and codomains. -/
theorem arrow_parts {a b x y : Ty}
    (cv : Conv (.arr a b) (.arr x y)) : Conv a x ∧ Conv b y :=
  RigidAtoms.conv_arr_parts cv

/-- The domain part of ordinary arrow conversion. -/
theorem arrow_input {a b x y : Ty}
    (cv : Conv (.arr a b) (.arr x y)) : Conv a x :=
  (RigidAtoms.conv_arr_parts cv).1

/-- Recover one constructor from an actual arrow lookup of a quantified
operator.

If the slot contains `∀q.(left → right) → result`, and the same slot is typed
at `input → output`, then one `k : q` converts the whole operator input
`left[k] → right[k]` to `input` and converts `result[k]` to `output`.
No first-order or normal-form assumption is made on the types. -/
theorem operator_lookup
    {d : List Kind} {g : List Ty} {i : Nat}
    {q : Kind} {left right result input output : Ty}
    (slot : g[i]? = some (operator q left right result))
    (source : HasType d g (.var i) (.arr input output)) :
    ∃ k, HasKind d k q ∧
      Conv (.arr (instantiate left k) (instantiate right k)) input ∧
      Conv (instantiate result k) output := by
  obtain ⟨xs,args,dom,cod⟩ := ConstructorSource.read_operator
    (ks := [q]) (dom := .arr left right) (cod := result) slot source
  cases args with
  | cons kk tail =>
    cases tail
    rename_i k
    have sub : FiniteClients.prefixSub [k] = FiniteClients.oneSub k := by
      funext i; cases i <;> rfl
    rw [sub] at dom cod
    exact ⟨k,kk,dom,cod⟩

/-- Endpoint form of `operator_lookup` for an operand requested at an arrow.

This is the direct shape needed for `E = λf.λx.f x`: both endpoints are
obtained from the same `k`, while the operator's result remains available. -/
theorem operator_lookup_parts
    {d : List Kind} {g : List Ty} {i : Nat}
    {q : Kind} {left right result input output target : Ty}
    (slot : g[i]? = some (operator q left right result))
    (source : HasType d g (.var i) (.arr (.arr input output) target)) :
    ∃ k, HasKind d k q ∧
      Conv (instantiate left k) input ∧
      Conv (instantiate right k) output ∧
      Conv (instantiate result k) target := by
  obtain ⟨k, kk, whole, out⟩ := operator_lookup slot source
  obtain ⟨leftCv, rightCv⟩ := arrow_parts whole
  exact ⟨k, kk, leftCv, rightCv, out⟩

end FrontierResearch.Lowering.ConstructorWitness
