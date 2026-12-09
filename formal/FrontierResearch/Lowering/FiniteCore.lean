import FrontierResearch.Problem5.F1

/-!
# Finite-specialisation route

This module fixes a deliberately explicit fragment for issue #4.  `SlotExpr`
contains only proper arrows, ordinary `∀★`, and exact applications `H Gᵢ` to a
finite list of supplied unary constructors.  `SlotTyping` is an independent
`var`/`lam`/`app` subject skeleton; it does not mention F₁ or assume a target
typing.  `omega_slotTyping_high_gen` replays that skeleton below one genuine
order-two `gen`, while `first_slotTyping_closed` replaces each observed slot
by an ordinary `star` variable and closes those variables with F₁ `gen` rules.
`sameTermFiniteSpecialization` packages both derivations for the identical raw
subject.  `omega_identity_high_component` separately exercises source
`gen`/`inst`/β-conversion for a high constructor `λg. g A`.

The slot contract records kindability in both systems and substitution
stability (`ClosedSlotFamily`).  Exact syntax is intentional: two arguments
that are merely constructor-convertible are not identified by this map, since
assigning them unrelated representatives would require a target conversion
between those representatives.  Conversion-quotient coherence is therefore a
separate obligation, not silently assumed here.  This is a checked fragment,
not a claim about all Fω typings or about the historical 1993 result.
-/

namespace FrontierResearch
namespace Lowering
namespace Finite

open Problem5
open Problem5.Omega
open Problem5.F1

/-- The kind of the distinguished constructor in the finite-specialisation route. -/
abbrev highKind : Kind := .arr (.arr .star .star) .star

/-- The kind of each closed constructor supplied to the distinguished constructor. -/
abbrev unaryKind : Kind := .arr .star .star

/-- A small, explicit syntax for first-order proper bodies that use a high
constructor only at a finite list of closed unary slots.  The `all` node is an
ordinary proper-type quantifier; there are no hidden target-typing premises in
this source-side syntax. -/
inductive SlotExpr (slots : List Ty) where
  | slot (index : Fin slots.length)
  | arr (dom cod : SlotExpr slots)
  | all (body : SlotExpr slots)
  deriving Repr

namespace SlotExpr

/-- Source interpretation: the distinguished high constructor is at `depth`.
The surrounding context is `star^depth, highKind`. -/
def omega (slots : List Ty) (depth : Nat) : SlotExpr slots → Ty
  | .slot i => .app (.var depth) (slots.get i)
  | .arr a b => .arr (omega slots depth a) (omega slots depth b)
  | .all b => .all .star (omega slots (depth + 1) b)

/-- First-order interpretation: one ordinary `star` declaration is allocated
for each observed high-constructor application. -/
def first (slots : List Ty) (depth : Nat) : SlotExpr slots → Ty
  | .slot i => .var (depth + i.val)
  | .arr a b => .arr (first slots depth a) (first slots depth b)
  | .all b => .all .star (first slots (depth + 1) b)

end SlotExpr

/-- A subject skeleton carries only ordinary arrow/quantifier annotations.  It
is independent of either target typing relation; the two translations below
replay its three Curry rules into the source and first-order calculi. -/
inductive SlotTyping (slots : List Ty) : List (SlotExpr slots) → Term →
    SlotExpr slots → Prop where
  | var {ctx : List (SlotExpr slots)} {i : Nat} {a : SlotExpr slots} :
      ctx[i]? = some a → SlotTyping slots ctx (.var i) a
  | lam {ctx : List (SlotExpr slots)} {a b : SlotExpr slots} {m : Term} :
      SlotTyping slots (a :: ctx) m b →
      SlotTyping slots ctx (.lam m) (.arr a b)
  | app {ctx : List (SlotExpr slots)} {a b : SlotExpr slots}
      {f u : Term} :
      SlotTyping slots ctx f (.arr a b) →
      SlotTyping slots ctx u a →
      SlotTyping slots ctx (.app f u) b

def slotCtxOmega (slots : List Ty) (ctx : List (SlotExpr slots)) : List Ty :=
  ctx.map (fun e => e.omega slots 0)

def slotCtxFirst (slots : List Ty) (ctx : List (SlotExpr slots)) : List Ty :=
  ctx.map (fun e => e.first slots 0)

theorem map_getElem? {α β : Type} (f : α → β) {ctx : List α} {i : Nat}
    {a : α} (h : ctx[i]? = some a) : (ctx.map f)[i]? = some (f a) := by
  rw [List.getElem?_map, h]
  rfl

/-- Close a type by adding `n` ordinary type quantifiers. -/
def closeSlots : Nat → Ty → Ty
  | 0, t => t
  | n + 1, t => closeSlots n (.all .star t)

/-- An observed unary constructor carries a kind certificate valid in every context.
Quantifier-free arguments are examples. This predicate also allows quantified types. -/
def OmegaClosedUnary (g : Ty) : Prop :=
  ∀ d : List Kind, Omega.HasKind d g unaryKind

def FirstClosedUnary (g : Ty) : Prop :=
  ∀ d : List Kind, F1.HasKind d g unaryKind

def OmegaClosedProper (a : Ty) : Prop :=
  ∀ d : List Kind, Omega.HasKind d a .star

def FirstClosedProper (a : Ty) : Prop :=
  ∀ d : List Kind, F1.HasKind d a .star

def OmegaSlotFamily (slots : List Ty) : Prop :=
  ∀ d : List Kind, ∀ i : Fin slots.length,
    Omega.HasKind d (slots.get i) unaryKind

def FirstSlotFamily (slots : List Ty) : Prop :=
  ∀ d : List Kind, ∀ i : Fin slots.length,
    F1.HasKind d (slots.get i) unaryKind

/-- Syntactic closedness as substitution stability.  It is kept separate from
the kind certificates so the high `inst` proof cannot silently change an
argument slot while substituting for the distinguished variable. -/
def ClosedSlotFamily (slots : List Ty) : Prop :=
  ∀ (s : Nat → Ty) (i : Fin slots.length),
    Ty.subst s (slots.get i) = slots.get i

def ClosedTy (a : Ty) : Prop := ∀ s : Nat → Ty, Ty.subst s a = a

def FiniteSlotFamily (slots : List Ty) : Prop :=
  OmegaSlotFamily slots ∧ FirstSlotFamily slots ∧ ClosedSlotFamily slots

/-- A high constructor which applies its unary argument to one fixed closed
proper type.  It is used below to exercise the source `inst` and `conv` rules,
not just a vacuous high quantifier. -/
def highAbs (base : Ty) : Ty :=
  .abs unaryKind (.app (.var 0) base)

def component (g base : Ty) : Ty := .app g base

theorem omega_highAbs_kind (base : Ty) (hBase : OmegaClosedProper base) :
    Omega.HasKind [] (highAbs base) highKind := by
  apply Omega.HasKind.abs
  apply Omega.HasKind.app
  · apply Omega.HasKind.var
    rfl
  · exact hBase _

theorem first_component_kind (g base : Ty) (hG : FirstClosedUnary g)
    (hBase : FirstClosedProper base) :
    F1.HasKind [] (component g base) .star := by
  exact F1.HasKind.app (by simpa using hG []) (by simpa using hBase [])

theorem omega_component_kind (g base : Ty) (hG : OmegaClosedUnary g)
    (hBase : OmegaClosedProper base) :
    Omega.HasKind [] (component g base) .star := by
  exact Omega.HasKind.app (by simpa using hG []) (by simpa using hBase [])

theorem omega_high_lookup (depth : Nat) :
    (List.replicate depth (.star : Kind) ++ [highKind])[depth]? = some highKind := by
  simp [highKind]

theorem first_slot_lookup (slots : List Ty) (depth : Nat)
    (i : Fin slots.length) :
    ((List.replicate depth (.star : Kind) ++
      List.replicate slots.length (.star : Kind))[depth + i.val]?) = some .star := by
  simp [i.isLt]

theorem omega_slot_kind (slots : List Ty) (hSlots : OmegaSlotFamily slots)
    (depth : Nat) (i : Fin slots.length) :
    Omega.HasKind (List.replicate depth (.star : Kind) ++ [highKind])
      (slots.get i) unaryKind :=
  hSlots _ i

theorem first_slot_kind (slots : List Ty) (hSlots : FirstSlotFamily slots)
    (depth : Nat) (i : Fin slots.length) :
    F1.HasKind (List.replicate depth (.star : Kind) ++ List.replicate slots.length .star)
      (slots.get i) unaryKind :=
  hSlots _ i

theorem omega_kind (slots : List Ty) (hSlots : OmegaSlotFamily slots)
    (depth : Nat) (e : SlotExpr slots) :
    Omega.HasKind (List.replicate depth (.star : Kind) ++ [highKind])
      (e.omega slots depth) .star := by
  induction e generalizing depth with
  | slot i =>
      apply Omega.HasKind.app
      · apply Omega.HasKind.var
        exact omega_high_lookup depth
      · exact omega_slot_kind slots hSlots depth i
  | arr a b iha ihb =>
      exact .arr (iha depth) (ihb depth)
  | all b ih =>
      simpa [SlotExpr.omega, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using
        (Omega.HasKind.all (ih (depth + 1)))

/-- The target body uses slot indices only. Its kinding is independent of the source inputs. -/
theorem first_kind_of_shape (slots : List Ty)
    (depth : Nat) (e : SlotExpr slots) :
    F1.HasKind (List.replicate depth (.star : Kind) ++ List.replicate slots.length .star)
      (e.first slots depth) .star := by
  induction e generalizing depth with
  | slot i =>
      exact F1.HasKind.var (first_slot_lookup slots depth i)
  | arr a b iha ihb =>
      exact .arr (iha depth) (ihb depth)
  | all b ih =>
      simpa [SlotExpr.first, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using
        (F1.HasKind.all (ih (depth + 1)))

theorem first_kind (slots : List Ty) (_hSlots : FirstSlotFamily slots)
    (depth : Nat) (e : SlotExpr slots) :
    F1.HasKind (List.replicate depth (.star : Kind) ++ List.replicate slots.length .star)
      (e.first slots depth) .star := first_kind_of_shape slots depth e

theorem omega_slotTyping {slots : List Ty} (hSlots : OmegaSlotFamily slots)
    {ctx : List (SlotExpr slots)} {m : Term} {a : SlotExpr slots}
    (h : SlotTyping slots ctx m a) :
    Omega.HasType [highKind] (slotCtxOmega slots ctx) m
      (a.omega slots 0) := by
  induction h with
  | var hlookup =>
      apply Omega.HasType.var
      · exact map_getElem? (fun e => e.omega slots 0) hlookup
      · exact omega_kind slots hSlots 0 _
  | lam hbody ih =>
      apply Omega.HasType.lam
      · exact omega_kind slots hSlots 0 _
      · simpa [slotCtxOmega, SlotExpr.omega] using ih
  | app hfun harg ihfun iharg =>
      exact Omega.HasType.app (by simpa [SlotExpr.omega] using ihfun)
        (by simpa [SlotExpr.omega] using iharg)

theorem first_slotTyping {slots : List Ty} (hSlots : FirstSlotFamily slots)
    {ctx : List (SlotExpr slots)} {m : Term} {a : SlotExpr slots}
    (h : SlotTyping slots ctx m a) :
    F1.HasType (List.replicate slots.length (.star : Kind))
      (slotCtxFirst slots ctx) m (a.first slots 0) := by
  induction h with
  | var hlookup =>
      apply F1.HasType.var
      · exact map_getElem? (fun e => e.first slots 0) hlookup
      · exact first_kind slots hSlots 0 _
  | lam hbody ih =>
      apply F1.HasType.lam
      · exact first_kind slots hSlots 0 _
      · simpa [slotCtxFirst, SlotExpr.first] using ih
  | app hfun harg ihfun iharg =>
      exact F1.HasType.app (by simpa [SlotExpr.first] using ihfun)
        (by simpa [SlotExpr.first] using iharg)

/-- Same-term high generalization for every closed skeleton in the fragment. -/
theorem omega_slotTyping_high_gen {slots : List Ty}
    (hSlots : OmegaSlotFamily slots) {m : Term} {a : SlotExpr slots}
    (h : SlotTyping slots [] m a) :
    Omega.HasType [] [] m (.all highKind (a.omega slots 0)) := by
  apply Omega.HasType.gen
  simpa [slotCtxOmega] using omega_slotTyping hSlots h

/-- The source identity term witnesses a non-vacuous use of the high
constructor in a term typing: its binder type is the finite body. -/
theorem omega_identity_body (slots : List Ty) (hSlots : OmegaSlotFamily slots)
    (e : SlotExpr slots) :
    Omega.HasType [highKind] [] Term.identity
      (.arr (e.omega slots 0) (e.omega slots 0)) := by
  apply Omega.HasType.lam
  · exact omega_kind slots hSlots 0 e
  · apply Omega.HasType.var
    · rfl
    · exact omega_kind slots hSlots 0 e

theorem omega_identity_high_gen (slots : List Ty) (hSlots : OmegaSlotFamily slots)
    (e : SlotExpr slots) :
    Omega.HasType [] [] Term.identity
      (.all highKind (.arr (e.omega slots 0) (e.omega slots 0))) := by
  exact Omega.HasType.gen (omega_identity_body slots hSlots e)

theorem omega_identity_high_component (slots : List Ty)
    (hSlots : OmegaSlotFamily slots) (hClosed : ClosedSlotFamily slots)
    (base : Ty)
    (hBase : OmegaClosedProper base) (hBaseClosed : ClosedTy base)
    (i : Fin slots.length) :
    Omega.HasType [] [] Term.identity
      (.arr (component (slots.get i) base) (component (slots.get i) base)) := by
  let e : SlotExpr slots := .slot i
  have hgen := omega_identity_high_gen slots hSlots e
  have habs : Omega.HasKind [] (highAbs base) highKind :=
    omega_highAbs_kind base hBase
  have hinst := Omega.HasType.inst hgen habs
  dsimp [e, SlotExpr.omega, Omega.instantiate, Ty.subst, liftSub, Ty.rename] at hinst
  have hslot : Ty.subst (fun | 0 => highAbs base | n + 1 => .var n)
      (slots.get i) = slots.get i := hClosed _ i
  have hslot' : Ty.subst (fun | 0 => highAbs base | n + 1 => .var n)
      (slots[i.val]) = slots[i.val] := by
    exact hslot
  have hinst' : Omega.HasType [] [] Term.identity
      (.arr ((highAbs base).app (slots.get i))
        ((highAbs base).app (slots.get i))) := by
    have hEq :
        (Ty.arr ((highAbs base).app
          (Ty.subst (fun | 0 => highAbs base | n + 1 => .var n) (slots[i.val])))
          ((highAbs base).app
            (Ty.subst (fun | 0 => highAbs base | n + 1 => .var n) (slots[i.val])))) =
        (Ty.arr ((highAbs base).app (slots.get i))
          ((highAbs base).app (slots.get i))) := by
      rw [hslot']
      simp only [List.get_eq_getElem]
    exact hEq ▸ hinst
  apply Omega.HasType.conv hinst'
  · have hbeta : Omega.Conv ((highAbs base).app (slots.get i))
        (component (slots.get i) base) := by
      have hb : Omega.Conv
          (.app (.abs unaryKind (.app (.var 0) base)) (slots.get i))
          (Omega.instantiate (.app (.var 0) base) (slots.get i)) := .beta
      have hinstBody : Omega.instantiate (.app (.var 0) base) (slots.get i) =
          component (slots.get i) base := by
        change Ty.app (slots.get i)
          (Ty.subst (fun | 0 => slots.get i | n + 1 => .var n) base) =
          Ty.app (slots.get i) base
        rw [hBaseClosed]
      rw [hinstBody] at hb
      simpa [highAbs, component] using hb
    exact .arr hbeta hbeta
  · exact Omega.HasKind.arr
      (omega_component_kind (slots.get i) base (fun d => hSlots d i) hBase)
      (omega_component_kind (slots.get i) base (fun d => hSlots d i) hBase)

theorem first_identity_body (slots : List Ty) (hSlots : FirstSlotFamily slots)
    (e : SlotExpr slots) :
    F1.HasType (List.replicate slots.length .star) [] Term.identity
      (.arr (e.first slots 0) (e.first slots 0)) := by
  apply F1.HasType.lam
  · exact first_kind slots hSlots 0 e
  · apply F1.HasType.var
    · rfl
    · exact first_kind slots hSlots 0 e

theorem close_empty {n : Nat} {d : List Kind} {m : Term} {t : Ty}
    (h : F1.HasType (List.replicate n (.star : Kind) ++ d) [] m t) :
    F1.HasType d [] m (closeSlots n t) := by
  induction n generalizing d t with
  | zero =>
      simpa [closeSlots] using h
  | succ n ih =>
      have h' : F1.HasType (List.replicate n (.star : Kind) ++ d) [] m
          (.all .star t) := by
        simpa [List.replicate_succ] using
          (F1.HasType.gen (d := List.replicate n (.star : Kind) ++ d)
            (g := []) (m := m) (b := t) h)
      exact ih h'

/-- Finite specialization preserves the same raw subject after replacing each
slot application by an ordinary type variable and closing those variables. -/
theorem first_slotTyping_closed {slots : List Ty}
    (hSlots : FirstSlotFamily slots) {m : Term} {a : SlotExpr slots}
    (h : SlotTyping slots [] m a) :
    F1.HasType [] [] m (closeSlots slots.length (a.first slots 0)) := by
  have hbody := first_slotTyping hSlots h
  have hbody' : F1.HasType (List.replicate slots.length (.star : Kind) ++ [])
      [] m (a.first slots 0) := by
    simpa [slotCtxFirst] using hbody
  simpa using (close_empty hbody')

/-- Main same-term finite-specialisation theorem for the explicit fragment.
The source has one order-two binder, while the target closes one ordinary
`star` variable per observed slot.  The source and target subjects are
definitionally the same `m`; the closedness component is retained in the slot
contract because later high instantiations use it to preserve each argument. -/
theorem sameTermFiniteSpecialization {slots : List Ty}
    (hSlots : FiniteSlotFamily slots) {m : Term} {a : SlotExpr slots}
    (h : SlotTyping slots [] m a) :
    Omega.HasType [] [] m (.all highKind (a.omega slots 0)) ∧
      F1.HasType [] [] m (closeSlots slots.length (a.first slots 0)) := by
  exact ⟨omega_slotTyping_high_gen hSlots.1 h,
    first_slotTyping_closed hSlots.2.1 h⟩

theorem first_identity_closed (slots : List Ty)
    (hSlots : FirstSlotFamily slots) (e : SlotExpr slots) :
    F1.HasType [] [] Term.identity
      (closeSlots slots.length
        (.arr (e.first slots 0) (e.first slots 0))) := by
  have h := first_identity_body slots hSlots e
  have h' : F1.HasType (List.replicate slots.length (.star : Kind) ++ []) []
      Term.identity (.arr (e.first slots 0) (e.first slots 0)) := by
    simpa using h
  simpa using (close_empty h')

end Finite
end Lowering
end FrontierResearch
