import FrontierResearch.Lowering.FiniteCore
import FrontierResearch.Lowering.ConversionReflection

/-!
# Finite clients of one shared higher-order declaration

`FiniteCore` supplies the finite observation syntax.  This file gives the
corresponding client theorem: one source declaration contains one high
constructor variable, while the target declaration contains one ordinary
variable for every observed unary argument.  Each use may instantiate the
source variable with a different `λg.B`; the target use instantiates every
slot with the computed component `B[Gᵢ/g]`.

The result is deliberately a client theorem for the explicit finite fragment.
It makes no statement about arbitrary Fω derivations or about the historical
collapse claims.
-/

namespace FrontierResearch
namespace Lowering
namespace FiniteClients

open Problem5 Problem5.Omega
open ConversionCore
open Finite

abbrev highKind : Kind := Finite.highKind
abbrev unaryKind : Kind := Finite.unaryKind

/-! ## Substitution bookkeeping -/

/-- Remove a finite prefix of de Bruijn variables, replacing it by `xs`.
The tail is shifted down, as it is after instantiating nested quantifiers. -/
def prefixSub : List Ty → Nat → Ty
  | [], i => .var i
  | x :: _, 0 => x
  | _ :: xs, i + 1 => prefixSub xs i

/-- The substitution used by one quantifier instantiation. -/
def oneSub (x : Ty) : Nat → Ty
  | 0 => x
  | i + 1 => .var i

/-- Repeatedly lift a substitution below `d` surrounding binders. -/
def liftSubN : Nat → (Nat → Ty) → Nat → Ty
  | 0, s => s
  | d + 1, s => liftSub (liftSubN d s)

/-- Repeatedly rename a type under `d` surrounding binders. -/
def renameDepth : Nat → Ty → Ty
  | 0, t => t
  | d + 1, t => (renameDepth d t).rename Nat.succ

theorem liftSubN_at (d : Nat) (s : Nat → Ty) (i : Nat) :
    liftSubN d s (d + i) = renameDepth d (s i) := by
  induction d with
  | zero => simp [liftSubN, renameDepth]
  | succ d ih =>
      have h : d + 1 + i = (d + i) + 1 := by omega
      rw [h]
      simp only [liftSubN, liftSub]
      rw [ih]
      rfl

theorem subst_lift_one (s : Nat → Ty) (x : Ty) (i : Nat) :
    (liftSub s (i + 1)).subst (oneSub x) = s i := by
  change ((s i).rename Nat.succ).subst (oneSub x) = s i
  rw [tySR]
  have h : (fun j => oneSub x (Nat.succ j)) = Ty.var := by
    funext j
    rfl
  rw [h, tyIdentity]

theorem instantiate_prefix (t x : Ty) (xs : List Ty) :
    instantiate (t.subst (liftSub (prefixSub xs))) x =
      t.subst (prefixSub (x :: xs)) := by
  unfold instantiate
  rw [tySS]
  congr 1
  funext i
  cases i with
  | zero => rfl
  | succ i =>
      change (liftSub (prefixSub xs) (i + 1)).subst (oneSub x) =
        prefixSub xs i
      exact subst_lift_one (prefixSub xs) x i

theorem prefixSub_map_get {α : Type} (f : α → Ty) (xs : List α)
    (i : Fin xs.length) :
    prefixSub (xs.map f) i.val = f (xs.get i) := by
  induction xs with
  | nil => exact False.elim (Nat.not_lt_zero _ i.isLt)
  | cons x xs ih =>
      refine Fin.cases ?_ (fun j => ?_) i
      · rfl
      · simpa [prefixSub] using ih j

/-! ## Filling a finite observation body -/

/-- Fill every observed slot.  `depth` records the surrounding binders so a
component is lifted exactly as ordinary substitution lifts it. -/
def fill (sub : Nat → Ty) : Nat → SlotExpr slots → Ty
  | d, .slot i => renameDepth d (sub i.val)
  | d, .arr a b => .arr (fill sub d a) (fill sub d b)
  | d, .all b => .all .star (fill sub (d + 1) b)

/-- The source substitution for a high constructor `λg.B`. -/
def highSub (b : Ty) : Nat → Ty
  | 0 => .abs unaryKind b
  | i + 1 => .var i

/-- Components computed independently at every supplied observation. -/
def componentSub (slots : List Ty) (b : Ty) : Nat → Ty :=
  prefixSub (slots.map (instantiate b))

theorem componentSub_get {slots : List Ty} (b : Ty) (i : Fin slots.length) :
    componentSub slots b i.val = instantiate b (slots.get i) := by
  exact prefixSub_map_get (fun g => instantiate b g) slots i

theorem first_subst_fill_at {slots : List Ty} (e : SlotExpr slots)
    (s : Nat → Ty) (d : Nat) :
    (e.first slots d).subst (liftSubN d s) = fill s d e := by
  induction e generalizing d with
  | slot i =>
      change liftSubN d s (d + i.val) = renameDepth d (s i.val)
      exact liftSubN_at d s i.val
  | arr a b ia ib =>
      simp only [SlotExpr.first, Ty.subst, fill]
      rw [ia d, ib d]
  | all b ib =>
      simp only [SlotExpr.first, Ty.subst, fill]
      change Ty.all .star
        ((SlotExpr.first slots (d + 1) b).subst
          (liftSubN (d + 1) s)) = _
      simpa [liftSubN] using congrArg (Ty.all .star) (ib (d + 1))

/-! ## Source high instantiation -/

theorem beta_renameDepth (b g : Ty) (d : Nat) :
    Omega.Conv
      (renameDepth d (Ty.app (.abs unaryKind b) g))
      (renameDepth d (instantiate b g)) := by
  induction d with
  | zero => exact .beta
  | succ d ih =>
      simpa [renameDepth] using ConversionNormal.convRename ih Nat.succ

theorem renameDepth_app (d : Nat) (a b : Ty) :
    renameDepth d (Ty.app a b) =
      Ty.app (renameDepth d a) (renameDepth d b) := by
  induction d with
  | zero => rfl
  | succ d ih =>
      simp only [renameDepth]
      rw [ih]
      rfl

theorem closed_renameDepth {t : Ty} (h : ClosedTy t) (d : Nat) :
    renameDepth d t = t := by
  have one : t.rename Nat.succ = t := by
    have hs := h (fun i => .var (Nat.succ i))
    rw [ConversionNormal.substVarRename] at hs
    exact hs
  induction d with
  | zero => rfl
  | succ d ih => simpa [renameDepth, ih] using one

theorem highSub_at (b : Ty) (d : Nat) :
    liftSubN d (highSub b) d = renameDepth d (.abs unaryKind b) := by
  induction d with
  | zero => rfl
  | succ d ih =>
      simp only [liftSubN, liftSub]
      rw [show d + 1 = d + 1 by rfl, ih]
      rfl

/-- Instantiating the high constructor computes every slot component, including
slots occurring below arbitrary proper-type quantifiers. -/
theorem source_fill_conv_at {slots : List Ty}
    (hSlots : FiniteSlotFamily slots) (b : Ty)
    (e : SlotExpr slots) (d : Nat) :
    Omega.Conv
      ((e.omega slots d).subst (liftSubN d (highSub b)))
      (fill (componentSub slots b) d e) := by
  induction e generalizing d with
  | slot i =>
      change Omega.Conv
        ((Ty.app (.var d) (slots.get i)).subst
          (liftSubN d (highSub b)))
        (renameDepth d (componentSub slots b i.val))
      simp only [Ty.subst]
      rw [highSub_at, hSlots.2.2 (liftSubN d (highSub b)) i]
      rw [componentSub_get]
      have h := beta_renameDepth b (slots.get i) d
      rw [renameDepth_app] at h
      have hClosed : ClosedTy (slots.get i) := fun s =>
        hSlots.2.2 s i
      rw [closed_renameDepth hClosed d] at h
      exact h
  | arr a c ia ic =>
      simp only [SlotExpr.omega, Ty.subst, fill]
      exact .arr (ia d) (ic d)
  | all b' ib =>
      simp only [SlotExpr.omega, Ty.subst, fill]
      exact .all (ib (d + 1))

/-! ## Eliminating the target quantifier prefix -/

theorem closeSlots_kind {n : Nat} {d : List Kind} {t : Ty}
    (h : F1.HasKind (List.replicate n (.star : Kind) ++ d) t .star) :
    F1.HasKind d (closeSlots n t) .star := by
  induction n generalizing d t with
  | zero => simpa [closeSlots] using h
  | succ n ih =>
      have h' : F1.HasKind (List.replicate n (.star : Kind) ++ d)
          (.all .star t) .star := by
        apply F1.HasKind.all
        simpa [List.replicate_succ] using h
      exact ih h'

/-- Instantiating `closeSlots n t` at an arbitrary list of proper types gives
the corresponding simultaneous de Bruijn substitution. -/
theorem closeSlots_inst {n : Nat} {d : List Kind} {g : List Ty}
    {m : Term} {t : Ty}
    (h : F1.HasType d g m (closeSlots n t))
    (xs : List Ty) (hn : xs.length = n)
    (hx : ∀ x ∈ xs, F1.HasKind d x .star) :
    F1.HasType d g m (t.subst (prefixSub xs)) := by
  induction n generalizing d g m t xs with
  | zero =>
      cases xs with
      | nil =>
          simpa [closeSlots, prefixSub, tyIdentity] using h
      | cons x xs => simp at hn
  | succ n ih =>
      cases xs with
      | nil => simp at hn
      | cons x xs =>
          have hn' : xs.length = n := by simpa using hn
          have hx' : ∀ y ∈ xs, F1.HasKind d y .star := by
            intro y hy
            exact hx y (by simp [hy])
          have h' : F1.HasType d g m
              (closeSlots n (.all .star t)) := by
            simpa [closeSlots] using h
          have htail := ih h' xs hn' hx'
          change F1.HasType d g m
            (.all .star (t.subst (liftSub (prefixSub xs)))) at htail
          have hinst := F1.HasType.inst htail (hx x (by simp))
          change F1.HasType d g m
            (instantiate (t.subst (liftSub (prefixSub xs))) x) at hinst
          rw [instantiate_prefix] at hinst
          exact hinst

/-! ## Shared clients -/

def highScheme (slots : List Ty) (e : SlotExpr slots) : Ty :=
  .all highKind (e.omega slots 0)

def lowScheme (slots : List Ty) (e : SlotExpr slots) : Ty :=
  closeSlots slots.length (e.first slots 0)

def declarations (scheme : Ty) (c : List (Option Ty)) : List Ty :=
  c.map (fun slot => slot.getD scheme)

private theorem declaration_lookup {i : Nat} {x : Option Ty}
    (h : c[i]? = some x) (s : Ty) :
    (declarations s c)[i]? = some (x.getD s) := by
  simp [declarations, List.getElem?_map, h]

private theorem highScheme_kind {slots : List Ty} (hSlots : FiniteSlotFamily slots)
    (e : SlotExpr slots) :
    Omega.HasKind [] (highScheme slots e) .star := by
  apply Omega.HasKind.all
  exact Finite.omega_kind slots hSlots.1 0 e

private theorem lowScheme_kind {slots : List Ty} (hSlots : FiniteSlotFamily slots)
    (e : SlotExpr slots) :
    F1.HasKind [] (lowScheme slots e) .star := by
  apply closeSlots_kind
  simpa [lowScheme] using (Finite.first_kind slots hSlots.2.1 0 e)

private theorem component_kinds {slots : List Ty} (hSlots : FiniteSlotFamily slots)
    (b : Ty) (hb : F1.HasKind [unaryKind] b .star) :
    ∀ x ∈ slots.map (instantiate b), F1.HasKind [] x .star := by
  intro x hx
  obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hx
  obtain ⟨i, hi⟩ := (List.mem_iff_get.mp hg)
  rw [← hi]
  exact F1.Boundary.kind_instantiate hb (hSlots.2.1 [] i)

theorem component_kind_at {slots : List Ty} (hSlots : FiniteSlotFamily slots)
    (b : Ty) (hb : F1.HasKind [unaryKind] b .star)
    (i : Fin slots.length) :
    F1.HasKind [] (componentSub slots b i.val) .star := by
  rw [componentSub_get]
  exact F1.Boundary.kind_instantiate hb (hSlots.2.1 [] i)

/-- A client may use the same shared declaration at any number of occurrences.
At each `use`, the source chooses its own body `B`; the target receives all
components `B[Gᵢ/g]` at once. -/
inductive Client (slots : List Ty) (e : SlotExpr slots) :
    List (Option Ty) → Term → Ty → Prop where
  | ordinary : c[i]? = some (some a) → F1.HasKind [] a .star →
      Client slots e c (.var i) a
  | use : c[i]? = some none → F1.HasKind [unaryKind] b .star →
      Client slots e c (.var i)
        (fill (componentSub slots b) 0 e)
  | lam : F1.HasKind [] a .star → Client slots e (some a :: c) m b →
      Client slots e c (.lam m) (.arr a b)
  | app : Client slots e c f (.arr a b) → Client slots e c u a →
      Client slots e c (.app f u) b
  | conv : Client slots e c m a → Omega.Conv a b → F1.HasKind [] b .star →
      Client slots e c m b

theorem Client.both {slots : List Ty} {e : SlotExpr slots}
    (hSlots : FiniteSlotFamily slots)
    (h : Client slots e c m a) :
    Omega.HasType [] (declarations (highScheme slots e) c) m a ∧
      F1.HasType [] (declarations (lowScheme slots e) c) m a := by
  induction h with
  | ordinary hv hk =>
      exact ⟨.var (declaration_lookup hv _) (F1.Embedding.hasKind_embed hk),
        .var (declaration_lookup hv _) hk⟩
  | use hv hb =>
      rename_i c i b
      have hs : Omega.HasType [] (declarations (highScheme slots e) c)
          (.var i) (highScheme slots e) :=
        .var (declaration_lookup hv _) (highScheme_kind hSlots e)
      have hHigh : Omega.HasKind [] (.abs unaryKind b) highKind :=
        .abs (F1.Embedding.hasKind_embed hb)
      have hSource := Omega.HasType.inst hs hHigh
      have hConv : Omega.Conv
          (instantiate (e.omega slots 0) (.abs unaryKind b))
          (fill (componentSub slots b) 0 e) := by
        change Omega.Conv
          ((e.omega slots 0).subst (highSub b))
          (fill (componentSub slots b) 0 e)
        exact source_fill_conv_at hSlots b e 0
      have hTarget0 : F1.HasType []
          (declarations (lowScheme slots e) c) (.var i)
          (lowScheme slots e) :=
        .var (declaration_lookup hv _) (lowScheme_kind hSlots e)
      have hTarget := closeSlots_inst hTarget0
        (slots.map (instantiate b)) (by simp)
        (component_kinds hSlots b hb)
      have hFillEq := first_subst_fill_at e (componentSub slots b) 0
      have hTarget' : F1.HasType []
          (declarations (lowScheme slots e) c) (.var i)
          (fill (componentSub slots b) 0 e) := hFillEq ▸ hTarget
      exact ⟨.conv hSource hConv
          (F1.Embedding.hasKind_embed (F1.Boundary.typing_is_proper hTarget')),
        hTarget'⟩
  | lam hk _ ih =>
      exact ⟨.lam (F1.Embedding.hasKind_embed hk) ih.1,
        .lam hk ih.2⟩
  | app _ _ iF iu => exact ⟨.app iF.1 iu.1, .app iF.2 iu.2⟩
  | conv _ eq hk ih =>
      exact ⟨.conv ih.1 eq (F1.Embedding.hasKind_embed hk),
        .conv ih.2 (ConversionReflection.reflect_conv
          (F1.Boundary.typing_is_proper ih.2) hk eq) hk⟩

theorem close_shared {slots : List Ty} {e : SlotExpr slots}
    (hSlots : FiniteSlotFamily slots)
    (h : Client slots e [none] m a) :
    Omega.HasType [] [] (.lam m)
      (.arr (highScheme slots e) a) ∧
    F1.HasType [] [] (.lam m)
      (.arr (lowScheme slots e) a) := by
  obtain ⟨hs, ht⟩ := h.both hSlots
  exact ⟨.lam (highScheme_kind hSlots e) hs,
    .lam (lowScheme_kind hSlots e) ht⟩

/-! ## Two observations and two independent source instantiations -/

def observationZero : Ty := .abs .star (.var 0)

def observationOne : Ty :=
  .abs .star (.arr (.var 0) (.var 0))

theorem observationZero_kind (d : List Kind) :
    F1.HasKind d observationZero unaryKind := by
  apply F1.HasKind.abs
  exact F1.HasKind.var (by rfl)

theorem observationOne_kind (d : List Kind) :
    F1.HasKind d observationOne unaryKind := by
  apply F1.HasKind.abs
  exact F1.HasKind.arr (.var rfl) (.var rfl)

theorem observationZero_closed (s : Nat → Ty) :
    observationZero.subst s = observationZero := by
  rfl

theorem observationOne_closed (s : Nat → Ty) :
    observationOne.subst s = observationOne := by
  rfl

def twoObservations : List Ty := [observationZero, observationOne]

def observationZeroIndex : Fin twoObservations.length := ⟨0, by decide⟩

def observationOneIndex : Fin twoObservations.length := ⟨1, by decide⟩

theorem twoObservations_index (i : Fin twoObservations.length) :
    i = observationZeroIndex ∨ i = observationOneIndex := by
  have hi : i.val < 2 := by simpa [twoObservations] using i.isLt
  have h : i.val = 0 ∨ i.val = 1 := by omega
  rcases h with h | h
  · left
    apply Fin.ext
    simpa [observationZeroIndex] using h
  · right
    apply Fin.ext
    simpa [observationOneIndex] using h

theorem finite_twoObservations : FiniteSlotFamily twoObservations := by
  refine ⟨?_, ?_, ?_⟩
  · intro d i
    rcases twoObservations_index i with rfl | rfl
    · simpa [twoObservations, observationZeroIndex] using
        F1.Embedding.hasKind_embed (observationZero_kind d)
    · simpa [twoObservations, observationOneIndex] using
        F1.Embedding.hasKind_embed (observationOne_kind d)
  · intro d i
    rcases twoObservations_index i with rfl | rfl
    · simpa [twoObservations, observationZeroIndex] using
        observationZero_kind d
    · simpa [twoObservations, observationOneIndex] using
        observationOne_kind d
  · intro s i
    rcases twoObservations_index i with rfl | rfl
    · simpa [twoObservations, observationZeroIndex] using
        observationZero_closed s
    · simpa [twoObservations, observationOneIndex] using
        observationOne_closed s

def twoObservationExpr : SlotExpr twoObservations :=
  .arr (.slot observationZeroIndex) (.slot observationOneIndex)

def clientUnit : Ty := .all .star (.arr (.var 0) (.var 0))

private theorem clientUnit_kind (d : List Kind) :
    F1.HasKind d clientUnit .star := by
  exact .all (.arr (.var rfl) (.var rfl))

def firstClientBody : Ty := .app (.var 0) clientUnit
def secondClientBody : Ty := .arr firstClientBody firstClientBody

private theorem firstClientBody_kind :
    F1.HasKind [unaryKind] firstClientBody .star := by
  exact .app (.var rfl) (clientUnit_kind _)

private theorem secondClientBody_kind :
    F1.HasKind [unaryKind] secondClientBody .star := by
  exact .arr firstClientBody_kind firstClientBody_kind

def firstClientInput : Ty := componentSub twoObservations firstClientBody 0
def firstClientOutput : Ty := componentSub twoObservations firstClientBody 1
def secondClientInput : Ty := componentSub twoObservations secondClientBody 0
def secondClientOutput : Ty := componentSub twoObservations secondClientBody 1
def clientConsumer : Ty :=
  .arr firstClientOutput (.arr secondClientOutput clientUnit)

def twoUseType : Ty :=
  .arr firstClientInput (.arr secondClientInput
    (.arr clientConsumer clientUnit))

def twoUseBody : Term := .lam (.lam (.lam
  (.app (.app (.var 0) (.app (.var 3) (.var 2)))
    (.app (.var 3) (.var 1)))))

theorem twoUseClient :
    Client twoObservations twoObservationExpr [none]
      twoUseBody twoUseType := by
  have hIn₁ := component_kind_at finite_twoObservations firstClientBody
    firstClientBody_kind
    observationZeroIndex
  have hOut₁ := component_kind_at finite_twoObservations firstClientBody
    firstClientBody_kind
    observationOneIndex
  have hIn₂ := component_kind_at finite_twoObservations secondClientBody
    secondClientBody_kind
    observationZeroIndex
  have hOut₂ := component_kind_at finite_twoObservations secondClientBody
    secondClientBody_kind
    observationOneIndex
  have hConsumer : F1.HasKind [] clientConsumer .star :=
    .arr hOut₁ (.arr hOut₂ (clientUnit_kind []))
  apply Client.lam hIn₁
  apply Client.lam hIn₂
  apply Client.lam hConsumer
  exact .app
    (.app (.ordinary rfl hConsumer)
      (.app (.use rfl firstClientBody_kind) (.ordinary rfl hIn₁)))
    (.app (.use rfl secondClientBody_kind) (.ordinary rfl hIn₂))

theorem twoUseSameTerm :
    Omega.HasType [] [] (.lam twoUseBody)
      (.arr (highScheme twoObservations twoObservationExpr) twoUseType) ∧
    F1.HasType [] [] (.lam twoUseBody)
      (.arr (lowScheme twoObservations twoObservationExpr) twoUseType) := by
  simpa using
    (close_shared finite_twoObservations twoUseClient)

theorem twoObservations_distinct :
    ¬ Omega.Conv observationZero observationOne := by
  have hZero : ConversionNormal.BetaNormal observationZero := .abs .var
  have hOne : ConversionNormal.BetaNormal observationOne :=
    .abs (.arr .var .var)
  intro eq
  obtain ⟨w, hwZero, hwOne⟩ := convJoin eq
  have eZero := ConversionNormal.normalStarEq hZero hwZero
  have eOne := ConversionNormal.normalStarEq hOne hwOne
  cases eZero.symm.trans eOne

theorem twoUse_first_input_conv :
    Omega.Conv firstClientInput clientUnit := by
  change Omega.Conv (Ty.app observationZero clientUnit) clientUnit
  simpa [observationZero, instantiate, Ty.subst, liftSub] using
    (Omega.Conv.beta (k := .star) (b := .var 0) (a := clientUnit))

theorem twoUse_first_output_conv :
    Omega.Conv firstClientOutput (.arr clientUnit clientUnit) := by
  change Omega.Conv (Ty.app observationOne clientUnit)
    (.arr clientUnit clientUnit)
  simpa [observationOne, instantiate, Ty.subst, liftSub] using
    (Omega.Conv.beta (k := .star)
      (b := .arr (.var 0) (.var 0)) (a := clientUnit))

theorem twoUse_second_input_conv :
    Omega.Conv secondClientInput (.arr clientUnit clientUnit) := by
  change Omega.Conv
    (.arr (Ty.app observationZero clientUnit)
      (Ty.app observationZero clientUnit))
    (.arr clientUnit clientUnit)
  have h := twoUse_first_input_conv
  exact .arr h h

theorem twoUse_second_output_conv :
    Omega.Conv secondClientOutput
      (.arr (.arr clientUnit clientUnit)
        (.arr clientUnit clientUnit)) := by
  change Omega.Conv
    (.arr (Ty.app observationOne clientUnit)
      (Ty.app observationOne clientUnit))
    (.arr (.arr clientUnit clientUnit)
      (.arr clientUnit clientUnit))
  have h : Omega.Conv (Ty.app observationOne clientUnit)
      (.arr clientUnit clientUnit) := twoUse_first_output_conv
  exact .arr h h

/- The normalized component table is:

       `G₀ = λz.z`       `G₁ = λz.z→z`
 `B₁`       U                 U→U
 `B₂`       U→U               (U→U)→(U→U)
-/
theorem twoUse_normalized_table :
    Omega.Conv firstClientInput clientUnit ∧
    Omega.Conv firstClientOutput (.arr clientUnit clientUnit) ∧
    Omega.Conv secondClientInput (.arr clientUnit clientUnit) ∧
    Omega.Conv secondClientOutput
      (.arr (.arr clientUnit clientUnit)
        (.arr clientUnit clientUnit)) :=
  ⟨twoUse_first_input_conv, twoUse_first_output_conv,
    twoUse_second_input_conv, twoUse_second_output_conv⟩

theorem twoUse_first_input_output_distinct :
    ¬ Omega.Conv firstClientInput firstClientOutput := by
  intro eq
  have h : Omega.Conv clientUnit (.arr clientUnit clientUnit) :=
    twoUse_first_input_conv.sym.trans
      (eq.trans twoUse_first_output_conv)
  have hUnit : ConversionNormal.BetaNormal clientUnit :=
    .all (.arr .var .var)
  have hArrow : ConversionNormal.BetaNormal (.arr clientUnit clientUnit) :=
    .arr hUnit hUnit
  obtain ⟨w, hwUnit, hwArrow⟩ := convJoin h
  have eUnit := ConversionNormal.normalStarEq hUnit hwUnit
  have eArrow := ConversionNormal.normalStarEq hArrow hwArrow
  cases eUnit.symm.trans eArrow

theorem twoUse_outputs_distinct :
    ¬ Omega.Conv firstClientOutput secondClientOutput := by
  have hLeft := twoUse_first_output_conv
  have hRight := twoUse_second_output_conv
  have hUnit : ConversionNormal.BetaNormal clientUnit :=
    .all (.arr .var .var)
  have hArrow : ConversionNormal.BetaNormal (.arr clientUnit clientUnit) :=
    .arr hUnit hUnit
  have hArrowArrow : ConversionNormal.BetaNormal
      (.arr (.arr clientUnit clientUnit)
        (.arr clientUnit clientUnit)) :=
    .arr hArrow hArrow
  intro eq
  have h : Omega.Conv (.arr clientUnit clientUnit)
      (.arr (.arr clientUnit clientUnit)
        (.arr clientUnit clientUnit)) :=
    hLeft.sym.trans (eq.trans hRight)
  obtain ⟨w, hw₁, hw₂⟩ := convJoin h
  have e₁ := ConversionNormal.normalStarEq hArrow hw₁
  have e₂ := ConversionNormal.normalStarEq hArrowArrow hw₂
  cases e₁.symm.trans e₂

end FiniteClients
end Lowering
end FrontierResearch
