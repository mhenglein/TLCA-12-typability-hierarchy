import FrontierResearch.Lowering.GrowingObservations
import FrontierResearch.Lowering.HiddenObservation

/-! Ordinary proof trees exercise the source-only checker. One example uses
self-application and an output without a convertible F₁ representative.
Another distinguishes two proof trees of exactly the same closed sequent. -/
namespace FrontierResearch.Lowering.TraceExamples

open Problem5 Problem5.Omega OmegaTrace ProducersSyntax SourceForms TraceLowering TraceCheck
open GrowingObservations (input input_kind input_normal input_injective)

/-- An explicit table contains the empty spine at ★, the first n unary
inputs at the order-two kind, and no rows at any other kind. -/
private structure Entries (k : Kind) where
  count : Nat
  obs : Fin count → Observation k
  normal : ∀ i n, ConversionNormal.BetaNormal ((obs i).apply (.var n))
  unique : ∀ i j, (obs i).apply (.var 0) = (obs j).apply (.var 0) → i = j

private def entries (width : Nat) : (k : Kind) → Entries k
  | .star => ⟨1, fun _ => .done, fun _ _ => .var, fun i j _ => Subsingleton.elim i j⟩
  | .arr (.arr .star .star) .star =>
    ⟨width, fun i => .arg (input i.val) (input_kind i.val) .done,
      fun i _ => .app .var (input_normal i.val) (by intro k b h; cases h),
      fun _ _ eq => Fin.ext (input_injective (Ty.app.inj eq).2)⟩
  | _ => ⟨0, Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩

def policy (width : Nat) : Policy where
  count k := (entries width k).count
  obs k := (entries width k).obs
  normal k := (entries width k).normal
  unique k := (entries width k).unique

private abbrev hUse (n : Nat) := Ty.app (.var 0) (input n)
private abbrev sType (n : Nat) := Ty.all Rigid.high (.arr (hUse n) (hUse n))

private theorem use_shape (h : n < w) : Shape (policy w) [Rigid.high] (hUse n) :=
  Shape.var (p := policy w) (d := [Rigid.high]) (n := 0) (k := Rigid.high) (i := (⟨n,h⟩ : Fin w)) (by rfl)

private theorem scheme_shape (h : n < w) : Shape (policy w) [] (sType n) :=
  .all (.arr (use_shape h) (use_shape h))

private theorem unit_shape (d : List Kind) : Shape (policy w) d Rigid.unitTy :=
  let v : Shape (policy w) (.star :: d) (.var 0) :=
    Shape.var (p := policy w) (d := .star :: d) (n := 0) (k := .star) (i := (0 : Fin 1)) (by rfl)
  .all (.arr v v)

private theorem use_kind (j : Nat) : HasKind [Rigid.high] (hUse j) .star := .app (.var rfl) (input_kind j)
private theorem closed_scheme : HasKind [] (sType n) .star := .all (.arr (use_kind n) (use_kind n))
private theorem unit_kind : HasKind d Rigid.unitTy .star := .all (.arr (.var rfl) (.var rfl))

def self : Term := .lam (.app (.var 0) (.var 0))

/-- The same p is first instantiated at F, then supplied as the argument.
F g = ∀K.K g → K g. The first use gives S(I) → S(I) by conversion. -/
def selfTrace : Trace [] [] self (.arr (sType 0) (sType 0)) := by
  have p : Trace [] [sType 0] (.var 0) (sType 0) := .var rfl closed_scheme
  have func := Trace.inst p (ProducersExamples.nestedInstance (w := [])).kind
  have cast : Trace [] [sType 0] (.var 0) (.arr (sType 0) (sType 0)) :=
    .conv func (.arr .beta .beta) (.arr closed_scheme closed_scheme)
  exact .lam closed_scheme (.app cast p)

private theorem seen_outputs (j : Fin ((policy w).count Rigid.high)) :
    Fits (policy w) [] (((policy w).obs Rigid.high j).apply Representability.highFunction) :=
  ⟨sType j.val, scheme_shape j.isLt, by
    change Conv (.app Representability.highFunction (input j.val)) (sType j.val)
    refine Conv.beta.trans ?_
    have lift (r : Nat → Nat) : (input j.val).rename r = input j.val := by
      rw [← ConversionNormal.substVarRename]
      exact Shared.closed_omega_sub (input_kind (d := []) j.val) _
    simp only [instantiate, Ty.subst, liftSub, lift]
    exact .refl⟩

theorem self_accepted (hw : 0 < w) : traceCheck (policy w) selfTrace = true := by
  apply (traceCheck_iff ..).mpr
  exact ⟨⟨_, scheme_shape hw, .refl⟩, ⟨⟨trivial, seen_outputs⟩, trivial⟩⟩

/-- Literal ordinary target for the one-input table. The incompatible
component is the actual output used at the instantiation inside selfTrace. -/
theorem self_at_one :
    HasType [] [] self (.arr Representability.quantified Representability.quantified) ∧
    F1.HasType [] [] self (.arr Rigid.unitTy Rigid.unitTy) ∧
    ¬ ∃ t, F1.HasKind [] t .star ∧ Conv Representability.component t := by
  let p := policy 1
  let h := frame p Rigid.high
  let x : Code [h] := .var (.here (0 : Fin 1))
  let a : Code [] := .all h (.arr x x)
  have cx : Canon p [Rigid.high] x := Canon.var (p := p) (d := [Rigid.high]) (n := 0) (k := Rigid.high) (i := (0 : Fin 1)) rfl
  have ca : Canon p [] a := .all (.arr cx cx)
  have cand : Canon p [] (.arr a a) := .arr ca ca
  exact ⟨selfTrace.typing,
    closed_at p selfTrace ((traceCheck_iff ..).mp (self_accepted (w := 1) (by decide))) cand .refl,
    Representability.no_component_representative⟩

/-- The endpoints do not depend on n. The second occurrence of q uses H
at input n inside a subterm whose type disappears from the conclusion. -/
def hiddenTrace (n : Nat) :
    Trace [] [] HiddenObservation.program (.arr Rigid.unitTy (sType 0)) := by
  let x := hUse 0
  let y := hUse n
  have kx := use_kind 0
  have ky := use_kind n
  have qx : Trace [Rigid.high] [.arr y y, x, Rigid.unitTy] (.var 2) Rigid.unitTy := .var rfl unit_kind
  have qy : Trace [Rigid.high] [y, x, Rigid.unitTy] (.var 2) Rigid.unitTy := .var rfl unit_kind
  have first : Trace [Rigid.high] [.arr y y, x, Rigid.unitTy] (.app (.var 2) (.var 1)) x :=
    .app (.inst qx kx) (.var rfl kx)
  have second : Trace [Rigid.high] [y, x, Rigid.unitTy] (.app (.var 2) (.var 0)) y :=
    .app (.inst qy ky) (.var rfl ky)
  exact .lam unit_kind (.gen (.lam kx (.app (.lam (.arr ky ky) first) (.lam ky second))))

private theorem fit (h : Shape p d t) : Fits p d t := ⟨t, h, .refl⟩

private theorem observed_iff (n w : Nat) : Fits (policy w) [Rigid.high] (hUse n) ↔ n < w := by
  refine ⟨?_, fun h => fit (use_shape h)⟩
  rintro ⟨u, hu, eq⟩
  have normal : ConversionNormal.BetaNormal (hUse n) := .app .var (input_normal n) (by intro k b h; cases h)
  obtain ⟨_, l, r⟩ := ConversionCore.convJoin eq
  have same := (ConversionNormal.normalStarEq normal l).symm.trans (ConversionNormal.normalStarEq (shape_normal hu) r)
  have good := (matches_iff (policy w) [Rigid.high] (hUse n)).mpr (same ▸ hu)
  change decide (∃ i : Fin w, ((Ty.var 0).app (input i.val)) = (Ty.var 0).app (input n)) = true at good
  obtain ⟨i, hi⟩ := of_decide_eq_true good
  exact (input_injective (Ty.app.inj hi).2) ▸ i.isLt

/-- If both inputs fit the table, the check accepts this specific proof.
Conversely its lambda domains force both inputs to occur in that table. -/
theorem hidden_iff (n w : Nat) : traceCheck (policy w) (hiddenTrace n) = true ↔ 0 < w ∧ n < w := by
  rw [traceCheck_iff]
  constructor
  · intro h
    exact ⟨(observed_iff 0 w).mp h.2.1, (observed_iff n w).mp h.2.2.2.1⟩
  · rintro ⟨first, second⟩
    have x := use_shape first
    have y := use_shape second
    exact ⟨fit (unit_shape []), fit x,
      ⟨fit (.arr y y), ⟨trivial, fun _ => fit x⟩, trivial⟩,
      ⟨fit y, ⟨trivial, fun _ => fit y⟩, trivial⟩⟩

#guard traceCheck (policy 1) selfTrace
#guard traceCheck (policy 2) (hiddenTrace 1)
#guard !traceCheck (policy 1) (hiddenTrace 1)

end FrontierResearch.Lowering.TraceExamples
