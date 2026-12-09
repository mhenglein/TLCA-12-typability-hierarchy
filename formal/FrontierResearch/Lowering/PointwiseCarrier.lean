import FrontierResearch.Lowering.GenericInterfaceSelectors
import FrontierResearch.Lowering.SchemeIntro

/-!
# Target declarations inferred from a checked pointwise body

The selector construction gives a function one declaration that can be
instantiated with a different first-order projection at each call.  This file
adds the missing target-side step for a fixed raw implementation.  The body is
checked while all selector variables are open.  Closing those variables then
gives the same raw lambda term a carrierScheme declaration.

The checker is deliberately exposed as a hypothesis.  It is executable and
its soundness is proved by SchemeIntro.checkAt_sound; the theorem therefore
does not assume a target typing of the lambda itself.
-/
namespace FrontierResearch
namespace Lowering
namespace PointwiseCarrier

open Problem5 Problem5.Omega
open GenericInterfaceSelectors
open Finite (SlotExpr)
open FiniteClients

private abbrev selectorKind (n : Nat) : Kind := arrows n .star

private def bindSelectors (q : Kind) : Nat → Ty → Ty
  | 0, t => t
  | k + 1, t => bindSelectors q k (.all q t)

/-- Public copy of the selector declaration.  The selector module's
private binder helper cannot be unfolded by a downstream theorem. -/
def pointwiseCarrierScheme {xs : List Ty} (n : Nat)
    (input output : SlotExpr xs) :=
  bindSelectors (selectorKind n) xs.length
    (.arr
      (argumentScheme n (fun i : Fin xs.length => .var i.val) input)
      (argumentScheme n (fun i : Fin xs.length => .var i.val) output))

/-- Check a body while its selector variables and pointwise argument are open.
The selector variables are ordered exactly as in carrierScheme. -/
def bodyCheck {xs : List Ty} (n : Nat) (input output : SlotExpr xs)
    (body : Term) (d : List Kind) : Bool :=
  SchemeIntro.checkAt
    (List.replicate xs.length (selectorKind n) ++ d)
    [argumentScheme n (fun i : Fin xs.length => .var i.val) input]
    body
    (argumentScheme n (fun i : Fin xs.length => .var i.val) output)

private theorem selector_var_kind {xs : List Ty} (n : Nat) (d : List Kind)
    (i : Fin xs.length) :
    F1.HasKind (List.replicate xs.length (selectorKind n) ++ d)
      (.var i.val) (selectorKind n) := by
  apply F1.HasKind.var
  simp [selectorKind, List.getElem?_append, i.isLt]

private theorem input_kind {xs : List Ty} (n : Nat) (input : SlotExpr xs)
    (d : List Kind) :
    F1.HasKind (List.replicate xs.length (selectorKind n) ++ d)
      (argumentScheme n (fun i : Fin xs.length => .var i.val) input) .star := by
  apply argument_kind
  intro i
  exact selector_var_kind n d i

private theorem close_selectors [F1.FirstKind q] (k : Nat)
    (h : F1.HasType (List.replicate k q ++ d) [] m t) :
    F1.HasType d [] m (bindSelectors q k t) := by
  induction k generalizing t with
  | zero =>
      simpa [bindSelectors] using h
  | succ k ih =>
      apply ih
      apply F1.HasType.gen
      simpa only [List.replicate_succ, List.cons_append, List.map_nil] using h

/-- A checked body yields one shared declaration for the raw implementation.

The source-side argument and result patterns may be different.  Their
selector variables are nevertheless shared, so each caller can choose a
different projection tuple while the implementation keeps one declaration. -/
theorem lambda_carrier_of_check {xs : List Ty} (n : Nat)
    (input output : SlotExpr xs) (body : Term) (d : List Kind)
    (h : bodyCheck n input output body d = true) :
    F1.HasType d [] (.lam body)
      (pointwiseCarrierScheme n input output) := by
  have hb :
      F1.HasType
        (List.replicate xs.length (selectorKind n) ++ d)
        [argumentScheme n (fun i : Fin xs.length => .var i.val) input]
        body
        (argumentScheme n (fun i : Fin xs.length => .var i.val) output) :=
    SchemeIntro.checkAt_sound h
  have hl :
      F1.HasType
        (List.replicate xs.length (selectorKind n) ++ d)
        []
        (.lam body)
        (.arr
          (argumentScheme n (fun i : Fin xs.length => .var i.val) input)
          (argumentScheme n (fun i : Fin xs.length => .var i.val) output)) :=
    .lam (input_kind n input d) hb
  exact close_selectors xs.length hl

/- The same result can be used when a caller already supplies the open-body
typing.  This form is useful when a source trace has done more than the
arrow-fragment checker can express. -/
theorem lambda_carrier_of_body {xs : List Ty} (n : Nat)
    (input output : SlotExpr xs) (body : Term) (d : List Kind)
    (h :
      F1.HasType
        (List.replicate xs.length (selectorKind n) ++ d)
        [argumentScheme n (fun i : Fin xs.length => .var i.val) input]
        body
        (argumentScheme n (fun i : Fin xs.length => .var i.val) output)) :
    F1.HasType d [] (.lam body)
      (pointwiseCarrierScheme n input output) := by
  have hl :
      F1.HasType
        (List.replicate xs.length (selectorKind n) ++ d)
        []
        (.lam body)
        (.arr
          (argumentScheme n (fun i : Fin xs.length => .var i.val) input)
          (argumentScheme n (fun i : Fin xs.length => .var i.val) output)) :=
    .lam (input_kind n input d) h
  exact close_selectors xs.length hl

end PointwiseCarrier
end Lowering
end FrontierResearch
