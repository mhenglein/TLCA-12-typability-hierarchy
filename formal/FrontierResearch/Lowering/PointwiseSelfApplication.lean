import FrontierResearch.Lowering.GenericInterfaceSelectors
import FrontierResearch.Lowering.SchemeIntro
import FrontierResearch.Lowering.Inhabitation

/-! A self-application control for the pointwise carrier proposal.

The source term is δ = λp.p p.  Its higher-order source type uses a
constructor H to make the argument p itself an instance of p's domain.  The
ordinary F₁ typing δ : U → U is still available by instantiating p at U.
The pointwise body checker deliberately does not perform this implicit
instantiation at a variable head, so it rejects the open body.  Finally, if
one postulates the stronger shared selector declaration, specializing its
selector to the constant U constructor would make Ω = δ δ typable.  This is
only a conditional control on that declaration. -/
namespace FrontierResearch.Lowering.PointwiseSelfApplication

open Problem5 Problem5.Omega
open GenericInterfaceSelectors
open Finite (SlotExpr)
open FiniteClients LocalColumns
open ConversionCore

private abbrev unary : Kind := .arr .star .star
private abbrev high : Kind := .arr unary .star

def U : Ty := .all .star (.arr (.var 0) (.var 0))
def G : Ty := .abs .star (.var 0)

def S : Ty :=
  .all high (.arr (.app (.var 0) G) (.app (.var 0) G))
private def Sbody : Ty := .arr (.app (.var 0) G) (.app (.var 0) G)

/- A cleaner source control uses only the observation A = H G.  Here the
argument p has type ∀H.H G.  One occurrence is instantiated at λ_.A→A and
the other at λ_.A. -/
def sourceSimple : Ty := .all high (.app (.var 0) G)
def sourceA : Ty := .app (.var 0) G
def sourceFunWitness : Ty :=
  .abs unary (.arr (.app (.var 1) G) (.app (.var 1) G))
def sourceArgWitness : Ty := .abs unary (.app (.var 1) G)

def delta : Term := .lam (.app (.var 0) (.var 0))
def omega : Term := .app delta delta

private theorem u_kind : F1.HasKind [] U .star := by
  exact .all (.arr (.var rfl) (.var rfl))

private theorem g_kind : HasKind [] G unary := by
  exact .abs (.var rfl)

private theorem s_kind : HasKind [] S .star := by
  exact .all (.arr (.app (.var rfl) (ProducersSyntax.omega_closed g_kind))
    (.app (.var rfl) (ProducersSyntax.omega_closed g_kind)))

private def constS : Ty := .abs unary S

private theorem constS_kind : HasKind [] constS high := by
  exact .abs (ProducersSyntax.omega_closed s_kind)

private theorem p_source :
    HasType [] [S] (.var 0) S := .var rfl s_kind

private theorem p_source_function :
    HasType [] [S] (.var 0) (.arr S S) := by
  have h := HasType.inst p_source constS_kind
  have c : Conv (instantiate Sbody constS) (.arr S S) := by
    change Conv (.arr (.app constS G) (.app constS G)) (.arr S S)
    exact .arr .beta .beta
  exact .conv h c (.arr s_kind s_kind)

/-- The source self-application has the same closed type as its argument. -/
theorem delta_source :
    HasType [] [] delta (.arr S S) := by
  apply Problem5.Omega.HasType.lam s_kind
  exact .app p_source_function p_source

private theorem sourceSimple_kind : HasKind [] sourceSimple .star := by
  exact .all (.app (.var rfl) (ProducersSyntax.omega_closed g_kind))

private theorem sourceA_kind : HasKind [high] sourceA .star := by
  exact .app (.var rfl) (ProducersSyntax.omega_closed g_kind)

private theorem sourceFunWitness_kind :
    HasKind [high] sourceFunWitness high := by
  exact .abs (.arr
    (.app (.var rfl) (ProducersSyntax.omega_closed g_kind))
    (.app (.var rfl) (ProducersSyntax.omega_closed g_kind)))

private theorem sourceArgWitness_kind :
    HasKind [high] sourceArgWitness high := by
  exact .abs (.app (.var rfl) (ProducersSyntax.omega_closed g_kind))

private theorem sourceSimple_rename :
    sourceSimple.rename Nat.succ = sourceSimple := by
  rfl

private theorem p_sourceSimple :
    HasType [high] [sourceSimple] (.var 0) sourceSimple :=
  .var rfl (ProducersSyntax.omega_closed sourceSimple_kind)

private theorem p_sourceSimple_function :
    HasType [high] [sourceSimple] (.var 0) (.arr sourceA sourceA) := by
  have h := HasType.inst p_sourceSimple sourceFunWitness_kind
  have c : Conv (instantiate (.app (.var 0) G) sourceFunWitness)
      (.arr sourceA sourceA) := by
    change Conv (.app sourceFunWitness G) (.arr sourceA sourceA)
    exact .beta
  exact .conv h c (.arr sourceA_kind sourceA_kind)

private theorem p_sourceSimple_argument :
    HasType [high] [sourceSimple] (.var 0) sourceA := by
  have h := HasType.inst p_sourceSimple sourceArgWitness_kind
  have c : Conv (instantiate (.app (.var 0) G) sourceArgWitness) sourceA := by
    change Conv (.app sourceArgWitness G) sourceA
    exact .beta
  exact .conv h c sourceA_kind

/-- A cleaner source witness uses only one closed monomorphic observation `G`.
The function occurrence of `p` is instantiated at `λ_.(H G → H G)` and the
argument occurrence at `λ_.H G`; both unary formals are ignored. -/
theorem delta_source_simple :
    HasType [] [] delta (.arr sourceSimple sourceSimple) := by
  apply Problem5.Omega.HasType.lam sourceSimple_kind
  apply Problem5.Omega.HasType.gen
  change HasType [high] [sourceSimple.rename Nat.succ]
    (.app (.var 0) (.var 0)) (.app (.var 0) G)
  rw [sourceSimple_rename]
  exact .app p_sourceSimple_function p_sourceSimple_argument

private theorem p_f1 :
    F1.HasType [] [U] (.var 0) U := .var rfl u_kind

/-- The same raw self-application body has an ordinary first-order typing. -/
theorem delta_f1 :
    F1.HasType [] [] delta (.arr U U) := by
  apply F1.HasType.lam u_kind
  have h := F1.HasType.inst p_f1 u_kind
  exact .app h p_f1

abbrev oneSlot : List Ty := [G]
def leaf : SlotExpr oneSlot := .slot ⟨0, by simp [oneSlot]⟩
def pattern : SlotExpr oneSlot := .arr leaf leaf

def carrier : Ty := carrierScheme 1 pattern pattern

def openBodyCheck : Bool :=
  SchemeIntro.checkAt [unary] [argumentScheme 1 (fun _ => .var 0) pattern]
    (.app (.var 0) (.var 0)) (argumentScheme 1 (fun _ => .var 0) pattern)

/-- The variable-head checker sees `p` as a universal scheme and does not
insert the instantiation required by `p p`.  This is a checker limitation,
not a proof that the stronger declaration is impossible. -/
theorem pointwise_check_rejects : openBodyCheck = false := by
  rfl

theorem literal_independent_check_rejects :
    SchemeIntro.checkAt [.star] [.arr (.var 0) (.var 0)]
      (.app (.var 0) (.var 0)) (.arr (.var 0) (.var 0)) = false := by
  rfl

def constU : Ty := .abs .star U

def constUN (n : Nat) : Ty := abstractArgs n U

theorem constUN_kind (n : Nat) :
    F1.HasKind [] (constUN n) (arrows n .star) := by
  apply abstract_kind
  simpa using (Shared.closed_kind (d := List.replicate n .star) u_kind)

private def coordsN (n : Nat) : Fin n → Ty := fun i => .var i.val

private theorem coordsN_kind (n : Nat) (i : Fin n) :
    F1.HasKind (List.replicate n .star) (coordsN n i) .star := by
  apply F1.HasKind.var
  simp [coordsN, i.isLt]

private theorem constUN_renamed (n : Nat) :
    renameDepth n (constUN n) = constUN n := by
  exact closed_renameDepth (fun s => Shared.closed_sub (constUN_kind n) s) n

private theorem const_application_conv (n : Nat) :
    F1.Conv (List.replicate n .star) .star
      (applyVector (renameDepth n (constUN n)) (coordsN n)) U := by
  rw [constUN_renamed]
  have hf : F1.HasKind (List.replicate n .star)
      (applyVector (constUN n) (coordsN n)) .star := by
    apply apply_kind (args := List.ofFn (coordsN n)) (k := .star)
    · simpa using (Shared.closed_kind (constUN_kind n))
    · intro a ha
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
      exact coordsN_kind n i
  have hu : F1.HasKind (List.replicate n .star) U .star :=
    Shared.closed_kind u_kind
  have raw := apply_abstract (List.ofFn (coordsN n)) U
  have raw' : Conv
      (applyVector (constUN n) (coordsN n))
      (U.subst (prefixSub (List.ofFn (coordsN n)))) := by
    simpa [applyVector, constUN] using raw
  rw [Shared.closed_omega_sub (F1.Embedding.hasKind_embed u_kind)] at raw'
  exact ConversionReflection.reflect_conv hf hu raw'

private theorem closeSlots_conv (n : Nat) {a b : Ty}
    (h : F1.Conv (List.replicate n .star) .star a b) :
    F1.Conv [] .star (Finite.closeSlots n a) (Finite.closeSlots n b) := by
  induction n generalizing a b with
  | zero => simpa [Finite.closeSlots] using h
  | succ n ih =>
      apply ih
      exact .all (by simpa only [List.replicate_succ, List.cons_append] using h)

private theorem argument_const_conv (n : Nat) :
    F1.Conv [] .star
      (argumentScheme n (fun _ => constUN n) pattern)
      (Finite.closeSlots n (.arr U U)) := by
  unfold argumentScheme
  simp only [pattern, leaf, fill, atIndex_eq]
  apply closeSlots_conv n
  exact .arr (const_application_conv n) (const_application_conv n)

private theorem constU_kind : F1.HasKind [] constU unary := by
  exact .abs (Inhabitation.kind_rename_succ u_kind)

def pConstU : Ty :=
  .all .star (.arr U U)

private theorem delta_generalized :
    F1.HasType [] [] delta pConstU := by
  have h := delta_f1
  have hw := TransportBoundaryMap.rename_typing (d := []) (e := [.star])
    (r := id) h (fun {_ _} hx => by simp at hx)
  have ru : U.rename id = U := by
    unfold U
    rfl
  rw [ConversionNormal.renameId] at hw
  apply F1.HasType.gen
  simpa [pConstU] using hw

def genericP : Ty :=
  .all .star (.arr (.app (.var 1) (.var 0)) (.app (.var 1) (.var 0)))

private theorem carrier_shape : carrier =
    .all unary (.arr genericP genericP) := by
  rfl

private theorem pConstU_kind : F1.HasKind [] pConstU .star := by
  exact .all (.arr (Inhabitation.kind_rename_succ u_kind)
    (Inhabitation.kind_rename_succ u_kind))

private theorem p_const_conv :
    F1.Conv [] .star (instantiate genericP constU) pConstU := by
  change F1.Conv [] .star
    (.all .star (.arr (.app constU (.var 0)) (.app constU (.var 0))))
    (.all .star (.arr U U))
  have b : F1.Conv [.star] .star (.app constU (.var 0)) U := by
    exact F1.Conv.beta (d := [.star]) (j := .star) (b := U) (a := .var 0)
      (Inhabitation.kind_rename_succ
        (Inhabitation.kind_rename_succ u_kind))
      (.var rfl) (.all (.arr (.var rfl) (.var rfl)))
  exact .all (.arr b b)

private theorem delta_generalized_n (n : Nat) :
    F1.HasType [] [] delta (Finite.closeSlots n (.arr U U)) := by
  have h := delta_f1
  have hw := TransportBoundaryMap.rename_typing (d := [])
    (e := List.replicate n .star) (r := id) h
    (fun {_ _} hx => by simp at hx)
  rw [ConversionNormal.renameId] at hw
  have hw' : F1.HasType (List.replicate n .star) [] delta (.arr U U) := by
    simpa using hw
  exact Producers.generalize_many (d := []) (g := []) n (by simpa using hw')

/-- If the proposed shared selector declaration were available, specializing
its selector to the constant U constructor and applying δ to its generalized
form would type Ω. -/
theorem shared_declaration_implies_omega
    (h : F1.HasType [] [] delta carrier) :
    ∃ t, F1.HasType [] [] omega t := by
  rw [carrier_shape] at h
  have hs := F1.HasType.inst h constU_kind
  have hs' : F1.HasType [] [] delta (.arr pConstU pConstU) :=
    .conv hs (.arr p_const_conv p_const_conv) (.arr pConstU_kind pConstU_kind)
  refine ⟨pConstU, ?_⟩
  exact .app hs' delta_generalized

theorem shared_declaration_implies_omega_typable
    (h : F1.HasType [] [] delta carrier) :
    F1.Typable omega := by
  obtain ⟨t, ht⟩ := shared_declaration_implies_omega h
  exact ⟨[], [], t, trivial, (by intro a h; cases h), ht⟩

/-- The constant-U selector works at every arity. It ignores all its proper
coordinates, so the same loop follows from any width-n carrier declaration. -/
theorem shared_declaration_implies_omega_any_width (n : Nat)
    (h : F1.HasType [] [] delta (carrierScheme n pattern pattern)) :
    F1.Typable omega := by
  have hs := F1.HasType.inst h (constUN_kind n)
  change F1.HasType [] [] delta
    (.arr
      ((argumentScheme n (fun _ : Fin oneSlot.length => .var 0) pattern).subst
        (oneSub (constUN n)))
      ((argumentScheme n (fun _ : Fin oneSlot.length => .var 0) pattern).subst
        (oneSub (constUN n)))) at hs
  have harg :
      (argumentScheme n (fun _ : Fin oneSlot.length => .var 0) pattern).subst
          (oneSub (constUN n)) =
        argumentScheme n (fun _ => constUN n) pattern := by
    rw [argument_sub]
    rfl
  rw [harg] at hs
  let pN := Finite.closeSlots n (.arr U U)
  have hpN : F1.HasKind [] pN .star :=
    F1.Boundary.typing_is_proper (delta_generalized_n n)
  have hs' : F1.HasType [] [] delta (.arr pN pN) :=
    .conv hs (.arr (argument_const_conv n) (argument_const_conv n))
      (.arr hpN hpN)
  have loop : F1.HasType [] [] omega pN := .app hs' (delta_generalized_n n)
  exact ⟨[], [], pN, trivial, (by intro a h; cases h), loop⟩

end FrontierResearch.Lowering.PointwiseSelfApplication
