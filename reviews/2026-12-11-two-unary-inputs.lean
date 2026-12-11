import FrontierResearch.Lowering.BinaryLowering
import FrontierResearch.Lowering.UnaryBinderBoundary

/-!
# Independent client for two unary inputs

This client keeps the original binary source closed.  Its only high variable
is `H`; the two proper observations are `l = H I` and `r = H D`, where `I` is
the identity unary constructor and `D` duplicates its proper argument.  The
source is typed by the first binary projection.  It is then passed to the
public lowering theorem before either caller is selected.

The two callers instantiate the same source declaration at different closed
observers of unary constructors.  `H₁ F = ∀X.F X → F X` gives the ends
`U` and `∀X.(X → X) → (X → X)`.  `H₂ F = F U` gives `U` and `U → U`.
All four ends are closed, proper, and inhabited.  The two requests are
separated by their literal arrow result, so neither direction can be inferred
from the other.
 -/
namespace FrontierResearch.Lowering.TwoUnaryInputsAudit

open Problem5 Problem5.Omega
open BinaryProbes BinaryLowering UnaryBinderBoundary

abbrev U : Ty := Rigid.unitTy
abbrev I : Ty := .abs .star (.var 0)
abbrev D : Ty := .abs .star (.arr (.var 0) (.var 0))

abbrev H1 : Ty := .abs Rigid.unary (UnaryBinderBoundary.body true)
abbrev H1I : Ty := UnaryBinderBoundary.output true false
abbrev H1D : Ty := UnaryBinderBoundary.output true true
abbrev H2 : Ty := .abs Rigid.unary (.app (.var 0) U)
abbrev H2I : Ty := U
abbrev H2D : Ty := .arr U U

abbrev l : Ty := .app (.var 0) I
abbrev r : Ty := .app (.var 0) D
abbrev A : Pair := (l, r)
abbrev B : Pair := (r, l)

abbrev originalBody : Ty :=
  source A B A B A B l r
abbrev originalSource : Ty := .all Rigid.high originalBody

private theorem U_kind : F1.HasKind [] U .star := by
  exact .all (.arr (.var rfl) (.var rfl))

private theorem I_kind : F1.HasKind [] I Rigid.unary := by
  exact .abs (.var rfl)

private theorem D_kind : F1.HasKind [] D Rigid.unary := by
  exact .abs (.arr (.var rfl) (.var rfl))

private theorem l_kind : HasKind [Rigid.high] l .star := by
  exact .app (.var rfl) (ProducersSyntax.omega_closed
    (F1.Embedding.hasKind_embed I_kind))

private theorem r_kind : HasKind [Rigid.high] r .star := by
  exact .app (.var rfl) (ProducersSyntax.omega_closed
    (F1.Embedding.hasKind_embed D_kind))

private theorem originalBody_kind : HasKind [Rigid.high] originalBody .star := by
  exact source_kind (a := A) (b := B) (c := A) (d := B) (p := A) (q := B)
    (x := l) (z := r)
    l_kind r_kind r_kind l_kind l_kind r_kind
    r_kind l_kind l_kind r_kind r_kind l_kind l_kind r_kind

private theorem originalSource_kind : HasKind [] originalSource .star :=
  .all originalBody_kind

private abbrev first : Ty :=
  .abs .star (.abs .star (.var 1))

private theorem first_kind : HasKind [Rigid.high] first binary := by
  exact .abs (.abs (.var (i := 1) rfl))

private theorem first_beta (s t : Ty) :
    Conv (eval first (s, t)) s := by
  apply Conv.trans (Conv.app Conv.beta Conv.refl)
  apply Conv.trans Conv.beta
  simp only [instantiate, Ty.subst, liftSub]
  have hsub : (fun | 0 => t | n+1 => .var n) = FiniteClients.oneSub t := by
    funext i
    cases i <;> rfl
  have hdrop : Ty.subst (fun | 0 => t | n+1 => .var n)
      (Ty.rename Nat.succ s) = s := by
    calc
      Ty.subst (fun | 0 => t | n+1 => .var n)
          (Ty.rename Nat.succ s) =
          Ty.subst (FiniteClients.oneSub t) (Ty.rename Nat.succ s) :=
        congrArg (fun sub => Ty.subst sub (Ty.rename Nat.succ s)) hsub
      _ = s := StateTransition.drop_rename s t
  exact hdrop.symm ▸ Conv.refl

private theorem original_source_types :
    HasType [] [] (F1.Q010.numeral 1) originalSource := by
  apply HasType.gen
  exact (source_iff (a := A) (b := B) (c := A) (d := B)
      (p := A) (q := B) (x := l) (z := r) originalBody_kind).mpr
    ⟨first, first, first_kind, first_kind,
      .refl, .refl, first_beta l r, first_beta r l⟩

/-! The high arguments and their exact observations. -/

private theorem H1_kind : HasKind [] H1 Rigid.high :=
  UnaryBinderBoundary.source true

private theorem H2_kind : HasKind [] H2 Rigid.high := by
  exact .abs (.app (.var rfl)
    (ProducersSyntax.omega_closed (F1.Embedding.hasKind_embed U_kind)))

private theorem H1_at_I : Conv (.app H1 I) H1I := by
  exact UnaryBinderBoundary.evaluates true false

private theorem H1_at_D : Conv (.app H1 D) H1D := by
  exact UnaryBinderBoundary.evaluates true true

private theorem H2_at_I : Conv (.app H2 I) H2I := by
  unfold H2 H2I I
  exact Conv.beta.trans Conv.beta

private theorem H2_at_D : Conv (.app H2 D) H2D := by
  unfold H2 H2D D
  exact Conv.beta.trans Conv.beta

private theorem H1I_kind : F1.HasKind [] H1I .star :=
  output_kind true false

private theorem H1D_kind : F1.HasKind [] H1D .star :=
  output_kind true true

private theorem H2I_kind : F1.HasKind [] H2I .star := U_kind

private theorem H2D_kind : F1.HasKind [] H2D .star := .arr U_kind U_kind

private theorem H1I_omega : HasKind [] H1I .star :=
  F1.Embedding.hasKind_embed H1I_kind

private theorem H1D_omega : HasKind [] H1D .star :=
  F1.Embedding.hasKind_embed H1D_kind

private theorem H2I_omega : HasKind [] H2I .star :=
  F1.Embedding.hasKind_embed H2I_kind

private theorem H2D_omega : HasKind [] H2D .star :=
  F1.Embedding.hasKind_embed H2D_kind

private theorem H1I_inhabited : F1.HasType [] [] (.lam (.var 0)) H1I :=
  inhabited false

private theorem H1D_inhabited : F1.HasType [] [] (.lam (.var 0)) H1D :=
  inhabited true

private theorem H2I_inhabited : F1.HasType [] [] Term.identity H2I :=
  F1.polymorphicIdentity

private theorem H2D_inhabited : F1.HasType [] [] Term.identity H2D := by
  exact F1.HasType.lam U_kind (F1.HasType.var rfl U_kind)

private theorem body_after (h l' r' : Ty)
    (hlr : Conv (.app h I) l') (hrr : Conv (.app h D) r') :
    Conv (originalBody.subst (FiniteClients.oneSub h))
      (source (l', r') (r', l') (l', r') (r', l')
        (l', r') (r', l') l' r') := by
  rw [show originalBody = source A B A B A B l r from rfl]
  rw [BinaryProbes.source_subst]
  change Conv
    (source (.app h I, .app h D) (.app h D, .app h I)
      (.app h I, .app h D) (.app h D, .app h I)
      (.app h I, .app h D) (.app h D, .app h I)
      (.app h I) (.app h D))
    (source (l', r') (r', l') (l', r') (r', l')
      (l', r') (r', l') l' r')
  exact BinaryProbes.source_congr
    hlr hrr hrr hlr hlr hrr hrr hlr hlr hrr hrr hlr hlr hrr

private theorem call_at (h l' r' : Ty) (hk : HasKind [] h Rigid.high)
    (kl : HasKind [] l' .star) (kr : HasKind [] r' .star)
    (hlr : Conv (.app h I) l') (hrr : Conv (.app h D) r') :
    HasType [] [originalSource] (.var 0)
      (source (l', r') (r', l') (l', r') (r', l')
        (l', r') (r', l') l' r') := by
  have lookup : HasType [] [originalSource] (.var 0) originalSource :=
    .var rfl (ProducersSyntax.omega_closed originalSource_kind)
  have instantiated := HasType.inst lookup hk
  exact .conv instantiated (body_after h l' r' hlr hrr)
    (ProducersSyntax.omega_closed (source_kind
      (a := (l', r')) (b := (r', l')) (c := (l', r')) (d := (r', l'))
      (p := (l', r')) (q := (r', l')) (x := l') (z := r')
      kl kr kr kl kl kr kr kl kl kr kr kl kl kr))

/-! The fourteen source slots are the two coordinates of `(l,r)` and
`(r,l)`, repeated exactly as the binary interface exposes them. -/

def sourceValues : Fin 14 → Ty
  | ⟨0, _⟩ => l
  | ⟨1, _⟩ => r
  | ⟨2, _⟩ => r
  | ⟨3, _⟩ => l
  | ⟨4, _⟩ => l
  | ⟨5, _⟩ => r
  | ⟨6, _⟩ => r
  | ⟨7, _⟩ => l
  | ⟨8, _⟩ => l
  | ⟨9, _⟩ => r
  | ⟨10, _⟩ => r
  | ⟨11, _⟩ => l
  | ⟨12, _⟩ => l
  | ⟨13, _⟩ => r

private theorem sourceValues_body :
    BinaryRepresentations.body sourceValues = originalBody := by
  rfl

private theorem source_for_uniform :
    HasType [] [] (F1.Q010.numeral 1)
      (OpenObservations.quantify [Rigid.high]
        (BinaryRepresentations.body sourceValues)) := by
  rw [sourceValues_body]
  exact original_source_types

theorem requested_ends_inhabited :
    F1.HasType [] [] (.lam (.var 0)) H1I ∧
    F1.HasType [] [] (.lam (.var 0)) H1D ∧
    F1.HasType [] [] Term.identity H2I ∧
    F1.HasType [] [] Term.identity H2D :=
  ⟨H1I_inhabited, H1D_inhabited, H2I_inhabited, H2D_inhabited⟩

private abbrev requestH1 : Ty :=
  source (H1I, H1D) (H1D, H1I) (H1I, H1D) (H1D, H1I)
    (H1I, H1D) (H1D, H1I) H1I H1D

private abbrev requestH2 : Ty :=
  source (H2I, H2D) (H2D, H2I) (H2I, H2D) (H2D, H2I)
    (H2I, H2D) (H2D, H2I) H2I H2D

private abbrev H1D_expected : Ty :=
  .all .star (.arr (.arr (.var 0) (.var 0))
    (.arr (.var 0) (.var 0)))

private abbrev client : Term := IdentityClientTraces.twoUseBody
private abbrev target : Ty :=
  .arr (.arr requestH1 (.arr requestH2 U)) U
private abbrev wholeProgram : Term :=
  .app (.lam client) (F1.Q010.numeral 1)

theorem requested_shapes :
    H1I = U ∧ H1D = H1D_expected ∧ H2I = U ∧ H2D = .arr U U := by
  constructor
  · rfl
  constructor
  · rfl
  constructor <;> rfl

private theorem requestH1_call :
    HasType [] [originalSource] (.var 0) requestH1 :=
  call_at H1 H1I H1D H1_kind H1I_omega H1D_omega H1_at_I H1_at_D

private theorem requestH2_call :
    HasType [] [originalSource] (.var 0) requestH2 :=
  call_at H2 H2I H2D H2_kind H2I_omega H2D_omega H2_at_I H2_at_D

private theorem requestH1_kind : F1.HasKind [] requestH1 .star := by
  exact BinaryProbes.source_first_kind
    H1I_kind H1D_kind H1D_kind H1I_kind H1I_kind H1D_kind
    H1D_kind H1I_kind H1I_kind H1D_kind H1D_kind H1I_kind
    H1I_kind H1D_kind

private theorem requestH2_kind : F1.HasKind [] requestH2 .star := by
  exact BinaryProbes.source_first_kind
    H2I_kind H2D_kind H2D_kind H2I_kind H2I_kind H2D_kind
    H2D_kind H2I_kind H2I_kind H2D_kind H2D_kind H2I_kind
    H2I_kind H2D_kind

private theorem request_result_of_conversion
    (eq : Conv requestH1 requestH2) : Conv H1D H2D := by
  change Conv (.arr _ (.arr _ (.arr H1I H1D)))
    (.arr _ (.arr _ (.arr H2I H2D))) at eq
  exact (RigidAtoms.conv_arr_parts
    (RigidAtoms.conv_arr_parts
      (RigidAtoms.conv_arr_parts eq).2).2).2

private theorem H1D_not_convertible_H2D : ¬ Conv H1D H2D := by
  intro eq
  exact (by decide : H1D ≠ H2D) (ObserverPairs.same_normal
    ((ConversionKeys.isNormal_iff _).1 (by decide))
    ((ConversionKeys.isNormal_iff _).1 (by decide)) eq)

private theorem requests_not_convertible :
    ¬ Conv requestH1 requestH2 := by
  intro eq
  exact H1D_not_convertible_H2D (request_result_of_conversion eq)

private theorem requests_incomparable :
    (¬ HasType [] [requestH1] (.var 0) requestH2) ∧
      ¬ HasType [] [requestH2] (.var 0) requestH1 := by
  exact ⟨fun h => requests_not_convertible
      (SharedLookupExamples.arrow_lookup h),
    fun h => H1D_not_convertible_H2D
      (request_result_of_conversion (SharedLookupExamples.arrow_lookup h).sym)⟩

/-! The public lowering theorem chooses one closed first-order declaration
before the two high constructors are supplied. -/

theorem one_supplier_two_unary_calls :
    ∃ p,
      F1.HasType [] [] (F1.Q010.numeral 1) p ∧
      HasType [] [p] (.var 0) originalSource ∧
      F1.HasType [] [p] (.var 0) requestH1 ∧
      F1.HasType [] [p] (.var 0) requestH2 ∧
      (¬ HasType [] [requestH1] (.var 0) requestH2) ∧
      ¬ HasType [] [requestH2] (.var 0) requestH1 := by
  obtain ⟨p, hp, highLookup, allCalls⟩ :=
    BinaryLowering.uniform (v := sourceValues) (outer := [Rigid.high])
      source_for_uniform
  have callH1 := requestH1_call
  have callH2 := requestH2_call
  have firstH1 := allCalls (d := []) (t := requestH1)
    True.intro requestH1_kind callH1
  have firstH2 := allCalls (d := []) (t := requestH2)
    True.intro requestH2_kind callH2
  rw [sourceValues_body] at highLookup
  exact ⟨p, hp, by simpa [OpenObservations.quantify, originalSource] using highLookup,
    firstH1, firstH2, requests_incomparable.1, requests_incomparable.2⟩

/-! Put the two lookups back into the shared binder.  The original Fω body
uses one declaration `originalSource` twice.  The replay uses the one `p`
returned above at both positions, and the outer application remains
unreduced. -/

theorem joint_use_same_result :
    ∃ p,
      HasType [] [] wholeProgram target ∧
      F1.HasType [] [] wholeProgram target ∧
      F1.HasType [] [] (F1.Q010.numeral 1) p ∧
      HasType [] [originalSource] client target ∧
      F1.HasType [] [p] client target := by
  obtain ⟨p, hp, _, lowH1, lowH2, _, _⟩ := one_supplier_two_unary_calls
  obtain ⟨trace, cover⟩ := IdentityClientTraces.two_uses
    (a := originalSource) (left := requestH1) (right := requestH2)
    (result := U) originalSource_kind requestH1_kind requestH2_kind U_kind
    requestH1_call requestH2_call
  have bodyOmega : HasType [] [originalSource] client target := trace.typing
  have sourceOmega : HasType [] [] (F1.Q010.numeral 1) originalSource :=
    original_source_types
  have bodyF1 : F1.HasType [] [p] client target :=
    IdentityClientTraces.replay cover (F1.Boundary.typing_is_proper hp)
      True.intro rfl (by
        intro j b ne h
        cases j with
        | zero => exact (ne rfl).elim
        | succ j => exact h) (by
        intro r hr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact lowH1
        · exact List.mem_singleton.mp hr ▸ lowH2)
  have wholeOmega : HasType [] [] wholeProgram target :=
    .app (.lam originalSource_kind bodyOmega) sourceOmega
  have wholeF1 : F1.HasType [] [] wholeProgram target :=
    .app (.lam (F1.Boundary.typing_is_proper hp) bodyF1) hp
  exact ⟨p, wholeOmega, wholeF1, hp, bodyOmega, bodyF1⟩

end FrontierResearch.Lowering.TwoUnaryInputsAudit
