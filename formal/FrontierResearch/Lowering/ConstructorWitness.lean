import FrontierResearch.Lowering.LookupNormalForm
import FrontierResearch.Lowering.NormalInversion
import FrontierResearch.Lowering.Rigid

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

private theorem conv_arr_parts {a b x y : Ty}
    (cv : Conv (.arr a b) (.arr x y)) : Conv a x ∧ Conv b y := by
  obtain ⟨z, left, right⟩ := convJoin cv
  obtain ⟨a', b', rootLeft, la, lb⟩ := TraceLowering.star_arrow left
  obtain ⟨x', y', rootRight, rx, ry⟩ := TraceLowering.star_arrow right
  obtain ⟨rfl, rfl⟩ := Ty.arr.inj (rootLeft.symm.trans rootRight)
  exact ⟨(starToConv la).trans (starToConv rx).sym,
    (starToConv lb).trans (starToConv ry).sym⟩

/-- Conversion between ordinary arrows converts their domains and codomains. -/
theorem arrow_parts {a b x y : Ty}
    (cv : Conv (.arr a b) (.arr x y)) : Conv a x ∧ Conv b y :=
  conv_arr_parts cv

/-- The domain part of ordinary arrow conversion. -/
theorem arrow_input {a b x y : Ty}
    (cv : Conv (.arr a b) (.arr x y)) : Conv a x :=
  (conv_arr_parts cv).1

/-! Before the first instantiation, the lookup can only move between
universals with the same binder and convertible body.  This helper is stated
with an external conversion so it also handles conversion nodes surrounding
the lookup. -/
private theorem leading_all
    {d : List Kind} {q : Kind} {left right result t : Ty}
    (h : LookupNormalForm.Elim d (operator q left right result) t) :
    ∀ {j b}, Conv t (.all j b) →
      j = q ∧ Conv (.arr (.arr left right) result) b := by
  induction h with
  | base =>
      intro j b cv
      change Conv (.all q (.arr (.arr left right) result)) (.all j b) at cv
      obtain ⟨eq, body⟩ := NormalInversion.all_parts cv
      exact ⟨eq.symm, body⟩
  | @inst q' b' a' h ha ih =>
      intro j b cv
      have prior := ih (j := _) (b := _) Conv.refl
      have bodyCv : Conv (.arr (.arr left right) result) b' := prior.2
      have impossible :
          Conv (instantiate (.arr (.arr left right) result) a') (.all j b) := by
        exact (Rigid.raw_sub bodyCv (fun | 0 => a' | n+1 => .var n)).trans cv
      exact (NormalInversion.arrow_not_all impossible).elim
  | conv h cv hk ih =>
      intro j b target
      exact ih (cv.trans target)

/-! Once an elimination reaches an arrow, it has crossed exactly the outer
quantifier of `operator`.  The first instantiation supplies the witness `k`;
all later nodes are conversions. -/
private theorem extract_elim
    {d : List Kind} {q : Kind} {left right result t : Ty}
    (h : LookupNormalForm.Elim d (operator q left right result) t) :
    ∀ {a b}, Conv t (.arr a b) →
      ∃ k, HasKind d k q ∧
        Conv (.arr (instantiate left k) (instantiate right k)) a ∧
        Conv (instantiate result k) b := by
  induction h with
  | base =>
      intro a b cv
      exact (NormalInversion.arrow_not_all cv.sym).elim
  | @inst q' b' a' h ha ih =>
      intro a b cv
      have prior := leading_all h (j := _) (b := _) Conv.refl
      obtain ⟨rfl, bodyCv⟩ := prior
      have instantiated :
          Conv (instantiate (.arr (.arr left right) result) a')
            (instantiate b' a') :=
        Rigid.raw_sub bodyCv (fun | 0 => a' | n+1 => .var n)
      dsimp [instantiate] at instantiated
      obtain ⟨inputCv, outputCv⟩ := conv_arr_parts (instantiated.trans cv)
      exact ⟨_, ha, inputCv, outputCv⟩
  | conv h cv hk ih =>
      intro a b target
      exact ih (cv.trans target)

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
  have normal := LookupNormalForm.of_hasType source rfl slot
  cases normal with
  | elim h => exact extract_elim h Conv.refl
  | gen h cv hk => exact (NormalInversion.arrow_not_all cv.sym).elim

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
