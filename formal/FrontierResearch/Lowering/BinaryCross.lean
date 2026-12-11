import FrontierResearch.Lowering.IndependentProbes
import FrontierResearch.Lowering.BinaryProbes
import FrontierResearch.Lowering.BinaryRepresentations

/-! A concrete crossed-dependency calculation for binary constructors.

The first constructor computes `s -> (t -> t)` and the second computes
`(u -> u) -> v`.  The two input equations therefore constrain opposite
coordinates.  This module records the exact coordinate equivalence, a fixed
F₁ supplier, and two genuine callers of one higher-order source. -/
namespace FrontierResearch.Lowering.BinaryCross

open Problem5 Problem5.Omega
open BinaryProbes ArrowObservationAlgebra

private abbrev U : Ty := Rigid.unitTy
private abbrev V : Ty := .arr U U
private abbrev W : Ty := .arr V V
private abbrev X : Ty := .arr V W

abbrev G : Ty := Ty.abs .star (Ty.abs .star
  (.arr (.var 1) (.arr (.var 0) (.var 0))))
abbrev Y : Ty := Ty.abs .star (Ty.abs .star
  (.arr (.arr (.var 1) (.var 1)) (.var 0)))

private abbrev binaryHigh : Kind := Rigid.high
private abbrev binaryId : Ty := Ty.abs .star (.var 0)

private abbrev highU : Ty := .app (.var 0) binaryId
private abbrev highV : Ty := .arr highU highU
private abbrev highW : Ty := .arr highV highV
private abbrev highX : Ty := .arr highV highW

private abbrev highA : Pair := (highV, highU)
private abbrev highB : Pair := (highV, highV)
private abbrev highC : Pair := (highU, highV)
private abbrev highD : Pair := (highU, highW)

private abbrev highSource : Ty :=
  BinaryProbes.source highA highB highC highD highA highB highW highX
private abbrev highScheme : Ty := Ty.all binaryHigh highSource

private def sourceValues : Fin 14 → Ty
  | ⟨0, _⟩ => highV
  | ⟨1, _⟩ => highU
  | ⟨2, _⟩ => highV
  | ⟨3, _⟩ => highV
  | ⟨4, _⟩ => highU
  | ⟨5, _⟩ => highV
  | ⟨6, _⟩ => highU
  | ⟨7, _⟩ => highW
  | ⟨8, _⟩ => highV
  | ⟨9, _⟩ => highU
  | ⟨10, _⟩ => highV
  | ⟨11, _⟩ => highV
  | ⟨12, _⟩ => highW
  | ⟨13, _⟩ => highX

private theorem sourceValues_cases (i : Fin 14) :
    i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨
      i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 := by
  omega

private abbrev a : Pair := (V, U)
private abbrev b : Pair := (V, V)
private abbrev c : Pair := (U, V)
private abbrev d : Pair := (U, W)

private theorem g_kind : F1.HasKind [] G binary := by
  exact .abs (.abs (.arr (.var rfl) (.arr (.var rfl) (.var rfl))))

private theorem y_kind : F1.HasKind [] Y binary := by
  exact .abs (.abs (.arr (.arr (.var rfl) (.var rfl)) (.var rfl)))

private theorem u_kind : F1.HasKind [] U .star :=
  F1.Boundary.typing_is_proper F1.polymorphicIdentity

private theorem v_kind : F1.HasKind [] V .star := .arr u_kind u_kind

private theorem w_kind : F1.HasKind [] W .star := .arr v_kind v_kind

private theorem x_kind : F1.HasKind [] X .star := .arr v_kind w_kind

/-! The same beta calculations with the distinguished `U` left arbitrary.
These are the reusable equations for a high outer context. -/

private theorem beta_g (s t : Ty) :
    Conv (eval G (s, t)) (.arr s (.arr t t)) := by
  apply Conv.trans (Conv.app Conv.beta Conv.refl)
  apply Conv.trans Conv.beta
  simp only [instantiate, Ty.subst, liftSub]
  have hsub : (fun | 0 => t | n+1 => .var n) = FiniteClients.oneSub t := by
    funext i
    cases i <;> rfl
  have hdrop : Ty.subst (fun | 0 => t | n+1 => .var n)
      (Ty.rename Nat.succ s) = s := by
    calc
      Ty.subst (fun | 0 => t | n+1 => .var n) (Ty.rename Nat.succ s) =
          Ty.subst (FiniteClients.oneSub t) (Ty.rename Nat.succ s) :=
        congrArg (fun sub => Ty.subst sub (Ty.rename Nat.succ s)) hsub
      _ = s := StateTransition.drop_rename s t
  apply Conv.arr
  · exact hdrop.symm ▸ Conv.refl
  · exact Conv.refl

private theorem beta_y (s t : Ty) :
    Conv (eval Y (s, t)) (.arr (.arr s s) t) := by
  apply Conv.trans (Conv.app Conv.beta Conv.refl)
  apply Conv.trans Conv.beta
  simp only [instantiate, Ty.subst, liftSub]
  have hsub : (fun | 0 => t | n+1 => .var n) = FiniteClients.oneSub t := by
    funext i
    cases i <;> rfl
  have hdrop : Ty.subst (fun | 0 => t | n+1 => .var n)
      (Ty.rename Nat.succ s) = s := by
    calc
      Ty.subst (fun | 0 => t | n+1 => .var n) (Ty.rename Nat.succ s) =
          Ty.subst (FiniteClients.oneSub t) (Ty.rename Nat.succ s) :=
        congrArg (fun sub => Ty.subst sub (Ty.rename Nat.succ s)) hsub
      _ = s := StateTransition.drop_rename s t
  apply Conv.arr
  · apply Conv.arr
    · exact hdrop.symm ▸ Conv.refl
    · exact hdrop.symm ▸ Conv.refl
  · exact Conv.refl

private theorem cross_a (u : Ty) :
    Conv (eval G (.arr u u, u)) (eval Y (u, .arr u u)) := by
  exact (beta_g (.arr u u) u).trans (beta_y u (.arr u u)).sym

private theorem cross_b (u : Ty) :
    Conv (eval G (.arr u u, .arr u u))
      (eval Y (u, .arr (.arr u u) (.arr u u))) := by
  exact (beta_g (.arr u u) (.arr u u)).trans
    (beta_y u (.arr (.arr u u) (.arr u u))).sym

private theorem cross_p (u : Ty) :
    Conv (eval G (.arr u u, u)) (.arr (.arr u u) (.arr u u)) := by
  exact beta_g (.arr u u) u

private theorem cross_q (u : Ty) :
    Conv (eval G (.arr u u, .arr u u))
      (.arr (.arr u u) (.arr (.arr u u) (.arr u u))) := by
  exact beta_g (.arr u u) (.arr u u)

/-- Exact coordinate reading for the two unrestricted binary witnesses.  The
left coordinate of `G` must agree with the duplicated input of `Y`, while the
duplicated right coordinate of `G` must agree with `Y`'s result. -/
theorem uniform_agreement (s t u v : Ty) :
    Conv (eval G (s, t)) (eval Y (u, v)) ↔
      Conv s (.arr u u) ∧ Conv (.arr t t) v := by
  constructor
  · intro h
    have arrows := (beta_g s t).sym.trans (h.trans (beta_y u v))
    exact RigidAtoms.conv_arr_parts arrows
  · rintro ⟨left, right⟩
    exact (beta_g s t).trans ((Conv.arr left right).trans (beta_y u v).sym)

private theorem binary_id_kind : F1.HasKind [] binaryId Rigid.unary := by
  exact .abs (.var rfl)

private theorem high_source_kind : HasKind [binaryHigh] highSource .star := by
  have hu : HasKind [binaryHigh] highU .star := by
    exact .app (.var rfl)
      (ProducersSyntax.omega_closed (F1.Embedding.hasKind_embed binary_id_kind))
  have hv : HasKind [binaryHigh] highV .star := .arr hu hu
  have hw : HasKind [binaryHigh] highW .star := .arr hv hv
  have hx : HasKind [binaryHigh] highX .star := .arr hv hw
  exact BinaryProbes.source_kind
    hv hu hv hv hu hv hu hw hv hu hv hv hw hx

private theorem sourceValues_proper :
    ∀ i, HasKind [binaryHigh] (sourceValues i) .star := by
  have hu : HasKind [binaryHigh] highU .star := by
    exact .app (.var rfl)
      (ProducersSyntax.omega_closed (F1.Embedding.hasKind_embed binary_id_kind))
  have hv : HasKind [binaryHigh] highV .star := .arr hu hu
  have hw : HasKind [binaryHigh] highW .star := .arr hv hv
  have hx : HasKind [binaryHigh] highX .star := .arr hv hw
  intro i
  rcases sourceValues_cases i with rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

private def gForm : Form [binaryHigh] 2 :=
  .arr (.arg 1) (.arr (.arg 0) (.arg 0))

private def yForm : Form [binaryHigh] 2 :=
  .arr (.arr (.arg 1) (.arg 1)) (.arg 0)

private theorem representation_fits :
    BinaryRepresentations.Fits sourceValues gForm yForm := by
  constructor
  · change Conv (.arr highV (.arr highU highU))
      (.arr (.arr highU highU) highV)
    exact .refl
  constructor
  · change Conv (.arr highV (.arr highV highV))
      (.arr (.arr highU highU) highW)
    exact .refl
  constructor
  · change Conv (.arr highV (.arr highU highU)) highW
    exact .refl
  · change Conv (.arr highV (.arr highV highV)) highX
    exact .refl

private theorem sourceValues_body :
    BinaryRepresentations.body sourceValues = highSource := by
  rfl

/-- The original higher-order declaration for the crossed binary family.  Its
outer high variable supplies the closed test type used by every binary pair. -/
theorem high_original :
    HasType [] [] (F1.Q010.numeral 1) highScheme := by
  apply HasType.gen
  have gk : HasKind [binaryHigh] G binary :=
    ProducersSyntax.omega_closed (F1.Embedding.hasKind_embed g_kind)
  have yk : HasKind [binaryHigh] Y binary :=
    ProducersSyntax.omega_closed (F1.Embedding.hasKind_embed y_kind)
  have hu : HasKind [binaryHigh] highU .star := by
    exact .app (.var rfl)
      (ProducersSyntax.omega_closed (F1.Embedding.hasKind_embed binary_id_kind))
  have hv : HasKind [binaryHigh] highV .star := .arr hu hu
  have hw : HasKind [binaryHigh] highW .star := .arr hv hv
  have hx : HasKind [binaryHigh] highX .star := .arr hv hw
  exact (BinaryProbes.source_iff high_source_kind).mpr
    ⟨G, Y, gk, yk, cross_a highU, cross_b highU,
      cross_p highU, cross_q highU⟩

private abbrev fixedSource : Ty :=
  BinaryProbes.source a b c d a b W X

/-- A single first-order declaration realizes the same raw `E` at the closed
crossed demand. -/
theorem fixed_supplier :
    F1.HasType [] [] (F1.Q010.numeral 1) fixedSource := by
  exact BinaryProbes.build_first
    (ctx := []) (a := a) (b := b) (c := c) (d := d) (p := a) (q := b)
    (x := W) (z := X) (g := G) (y := Y)
    v_kind u_kind v_kind v_kind u_kind v_kind u_kind w_kind
    v_kind u_kind v_kind v_kind w_kind x_kind g_kind y_kind
    (cross_a U) (cross_b U) (cross_p U) (cross_q U)

private def observer (t : Ty) : Ty :=
  Ty.abs Rigid.unary (.app (.var 0) t)

private def observedU (t : Ty) : Ty := .app (observer t) binaryId
private def observedV (t : Ty) : Ty := .arr (observedU t) (observedU t)
private def observedW (t : Ty) : Ty := .arr (observedV t) (observedV t)
private def observedX (t : Ty) : Ty := .arr (observedV t) (observedW t)

private def observedA (t : Ty) : Pair := (observedV t, observedU t)
private def observedB (t : Ty) : Pair := (observedV t, observedV t)
private def observedC (t : Ty) : Pair := (observedU t, observedV t)
private def observedD (t : Ty) : Pair := (observedU t, observedW t)

private def demandedA (t : Ty) : Pair := (.arr t t, t)
private def demandedB (t : Ty) : Pair := (.arr t t, .arr t t)
private def demandedC (t : Ty) : Pair := (t, .arr t t)
private def demandedD (t : Ty) : Pair :=
  (t, .arr (.arr t t) (.arr t t))

private def demand (t : Ty) : Ty :=
  BinaryProbes.source (demandedA t) (demandedB t) (demandedC t)
    (demandedD t) (demandedA t) (demandedB t)
    (.arr (.arr t t) (.arr t t))
    (.arr (.arr t t) (.arr (.arr t t) (.arr t t)))

private theorem demand_kind (kt : F1.HasKind [] t .star) :
    F1.HasKind [] (demand t) .star := by
  have v := F1.HasKind.arr kt kt
  have w := F1.HasKind.arr v v
  have x := F1.HasKind.arr v w
  exact BinaryProbes.source_first_kind
    v kt v v kt v kt w v kt v v w x

/-! A high caller observes its unary argument at `t`.  It therefore sends the
binary identity constructor to `t`, and the source sees exactly the closed
crossed demand above. -/

theorem caller (kt : F1.HasKind [] t .star) :
    HasType [] [highScheme] (.var 0) (demand t) := by
  have kh : HasKind [] (observer t) Rigid.high := by
    exact .abs (.app (.var rfl)
      (F1.Embedding.hasKind_embed (Shared.closed_kind kt)))
  have atT (g : Ty) : Conv (.app (observer t) g) (.app g t) := by
    have cv : Conv (.app (observer t) g)
        (instantiate (.app (.var 0) t) g) := .beta
    change Conv _ (.app g (instantiate t g)) at cv
    rwa [show instantiate t g = t from Shared.closed_sub kt _] at cv
  have uconv : Conv (observedU t) t :=
    (atT binaryId).trans .beta
  have vconv : Conv (observedV t) (.arr t t) :=
    .arr uconv uconv
  have wconv : Conv (observedW t) (.arr (.arr t t) (.arr t t)) :=
    .arr vconv vconv
  have xconv : Conv (observedX t)
      (.arr (.arr t t) (.arr (.arr t t) (.arr t t))) :=
    .arr vconv wconv
  have converted := BinaryProbes.source_congr
    (a := observedA t) (a' := demandedA t)
    (b := observedB t) (b' := demandedB t)
    (c := observedC t) (c' := demandedC t)
    (d := observedD t) (d' := demandedD t)
    (p := observedA t) (p' := demandedA t)
    (q := observedB t) (q' := demandedB t)
    (x := observedW t) (x' := .arr (.arr t t) (.arr t t))
    (z := observedX t) (z' := .arr (.arr t t) (.arr (.arr t t) (.arr t t)))
    vconv uconv vconv vconv uconv vconv uconv wconv
    vconv uconv vconv vconv wconv xconv
  have lookup : HasType [] [highScheme] (.var 0) highScheme :=
    .var rfl (ProducersSyntax.omega_closed (LocalKinding.proper high_original))
  have instantiated := HasType.inst lookup kh
  exact .conv instantiated converted
    (ProducersSyntax.omega_closed
      (F1.Embedding.hasKind_embed (demand_kind kt)))

private theorem sourceValues_scheme :
    OpenObservations.quantify [binaryHigh]
      (BinaryRepresentations.body sourceValues) = highScheme := by
  rw [sourceValues_body]
  rfl

/-! `uniform` chooses one closed first-order declaration from the source table.
The following public result records that one declaration, its original
higher-order lookup, and both exact first-order calls. -/
theorem shared_supplier :
    ∃ p, F1.HasType [] [] (F1.Q010.numeral 1) p ∧
      HasType [] [p] (.var 0) highScheme ∧
      F1.HasType [] [p] (.var 0) (demand U) ∧
      F1.HasType [] [p] (.var 0) (demand V) := by
  obtain ⟨p, supplier, lookup, allCalls⟩ :=
    BinaryRepresentations.uniform (outer := [binaryHigh])
      (v := sourceValues) sourceValues_proper
      (g := gForm) (y := yForm) representation_fits
  have highLookup : HasType [] [p] (.var 0) highScheme := by
    rw [← sourceValues_scheme]
    exact lookup
  have callU :
      HasType [] [OpenObservations.quantify [binaryHigh]
        (BinaryRepresentations.body sourceValues)] (.var 0) (demand U) := by
    rw [sourceValues_scheme]
    exact caller u_kind
  have callV :
      HasType [] [OpenObservations.quantify [binaryHigh]
        (BinaryRepresentations.body sourceValues)] (.var 0) (demand V) := by
    rw [sourceValues_scheme]
    exact caller v_kind
  have firstU : F1.HasType [] [p] (.var 0) (demand U) :=
    allCalls (d := []) (t := demand U) True.intro
      (demand_kind u_kind) callU
  have firstV : F1.HasType [] [p] (.var 0) (demand V) :=
    allCalls (d := []) (t := demand V) True.intro
      (demand_kind v_kind) callV
  exact ⟨p, supplier, highLookup, firstU, firstV⟩

/-- The two closed demands are genuine and incomparable.  The proof uses the
same exact variable lookup as a real caller, then separates their normal
forms; no tuple-direction encoding is involved. -/
theorem incomparable :
    (¬ HasType [] [demand U] (.var 0) (demand V)) ∧
      ¬ HasType [] [demand V] (.var 0) (demand U) := by
  have apart : ¬ Conv (demand U) (demand V) := fun eq =>
    (by decide : demand U ≠ demand V) (ObserverPairs.same_normal
      ((ConversionKeys.isNormal_iff _).1 (by decide))
      ((ConversionKeys.isNormal_iff _).1 (by decide)) eq)
  exact ⟨fun h => apart (SharedLookupExamples.arrow_lookup h),
    fun h => apart (SharedLookupExamples.arrow_lookup h).sym⟩

theorem two_closed_callers :
    HasType [] [highScheme] (.var 0) (demand U) ∧
      HasType [] [highScheme] (.var 0) (demand V) ∧
      (¬ HasType [] [demand U] (.var 0) (demand V)) ∧
      ¬ HasType [] [demand V] (.var 0) (demand U) := by
  exact ⟨caller u_kind, caller v_kind, incomparable.1, incomparable.2⟩

/-- The crossed constructors agree at both input observations. -/
theorem crossed_observations :
    F1.HasKind [] G binary ∧ F1.HasKind [] Y binary ∧
      Conv (eval G a) (eval Y c) ∧ Conv (eval G b) (eval Y d) ∧
      Conv (eval G a) W ∧ Conv (eval G b) X :=
  ⟨g_kind, y_kind, cross_a U, cross_b U, cross_p U, cross_q U⟩

/-- The four requested endpoints are proper and the cross equations are
available in the first-order fragment. -/
theorem crossed_kind :
    F1.HasKind [] U .star ∧ F1.HasKind [] V .star ∧
      F1.HasKind [] W .star ∧ F1.HasKind [] X .star :=
  ⟨u_kind, v_kind, w_kind, x_kind⟩

end FrontierResearch.Lowering.BinaryCross
