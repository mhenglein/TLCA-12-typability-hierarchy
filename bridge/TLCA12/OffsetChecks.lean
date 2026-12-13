import TLCA12.OffsetPaths
import TLCA12.OffsetTrail
import TLCA12.OffsetTreeBad

/-! Controls with genuine shifts, duplicated inputs and local tests
that miss a conflict deeper in the program. -/
namespace TLCA12.Offset.Examples
open FomegaCollapse Scheme Network
open Scheme.Checks (any)

private theorem finite : FiniteGraph Bool :=
  ⟨[true,false],by decide,by intro b; cases b <;> simp⟩

def two : Diagram Bool Bool Bool where
  slots b := if b then [true,false] else []
  src _ := false
  give b := [b]
  take _ := []

def uses : Paths Bool Bool Bool := ⟨fun v => [v],fun e => [false,e]⟩

private theorem sep : Separate any two uses := by
  intro x y h
  have e := h false true trivial
  cases x with
  | inl x | inr x =>
    cases y with
    | inl y | inr y =>
      cases x <;> cases y <;>
        simp [Paths.word,Diagram.owner,uses,two,Comparable,watch,List.cons_prefix_cons] at e ⊢

theorem shifted (r : Nat) (p : Bool → Option Tm) :
    Paths.typing any two.slots uses r p ↔ AtOrder r two.d p := by
  have b := pathBounds finite finite sep (by intro e; exact .refl _)
  apply b.iff_order
  refine ⟨fun _ => [],fun v e _ => ⟨[],[e],.refl _,?_⟩⟩
  exact .refl _

def parallel : Diagram Bool Bool Bool where
  slots := two.slots
  src _ := false
  give _ := []
  take b := if b then [false,true] else [false]

theorem noJoint : ¬ Joint any parallel := by
  intro h
  have e := (h.2 true false).watch_eq (a := false) (b := true) trivial
  simp [parallel,watch] at e

theorem stillAligned : Schedulable any parallel := by
  refine ⟨fun v => if v then [false,true] else [],?_⟩
  intro v e h
  cases v with
  | false => simp [parallel,two] at h
  | true =>
    cases e with
    | false => exact ⟨[true],[true],.refl _,.refl _⟩
    | true => exact ⟨[],[],.refl _,.refl _⟩

def cycle : Diagram Unit Bool Bool := ⟨fun _ => [true,false],fun _ => (),fun _ => [],fun b => [b]⟩

theorem cyclic (j : Nat) :
    ∃ t : Unit → Tm, (∀ v, (t v).Normal) ∧
      ∀ i, At any i cycle (fun v => some (t v)) ↔ j < i := by
  apply Offset.hierarchy
  · exact fun _ _ => .refl _
  · intro h
    exact h () ⟨0,.snoc .nil (by simp [Diagram.d,cycle])⟩

open Composition

def leaf : Shape Bool := .node (n := 0) Fin.elim0 Fin.elim0

def deeper : Shape Bool :=
  .node (n := 2) (fun _ => [false])
    (fun i => .node (n := 1) (fun _ => [decide (i.val = 0)]) (fun _ => leaf))

theorem localTest : Compatible any [false] [false] := fun _ _ _ => Or.inl (by simp)

theorem deepFailure (r : Nat) :
    ∃ p : Program, p.normal ∧ p.value = .ap Fan.delta Fan.delta ∧ Checks any r deeper p := by
  have l : [false,true] ∈ deeper.words := by decide
  have g : [false,false] ∈ deeper.words := by decide
  apply loop l g _ r
  intro h
  have e := h false true trivial
  simp [watch,Comparable,List.cons_prefix_cons] at e

end TLCA12.Offset.Examples
