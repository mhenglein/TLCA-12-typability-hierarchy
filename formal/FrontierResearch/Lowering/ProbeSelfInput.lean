import FrontierResearch.Lowering.ArrowPrefixes
import FrontierResearch.Lowering.VacuousPrefix

/-! One live binder makes the input to N polymorphic enough for Δ = λy.y y.
At an arbitrary first-order kind, apply the constructor to ⊥ until
it returns a proper type. A constant constructor can then give us
any proper type in scope, even the whole declaration of y. -/
namespace FrontierResearch.Lowering.ProbeSelfInput

open Problem5 Problem5.Omega
open ArrowPrefixes OpenObservations BinderMaps FreeHeadLowering FiniteClients

/-- Apply a constructor head to `bottom` at every first-order argument.  The
fallback branch is unreachable under `FirstKind`, but keeps the raw function
total so its kind-indexed lemmas can be stated by induction. -/
def applyBottom : Kind → Ty → Ty
  | .star, h => h
  | .arr .star k, h => applyBottom k (.app h bottom)
  | .arr (.arr _ _) _, h => h

/-- A constructor of any kind which constantly returns the live proper type
`a`.  Its abstractions are the first-order constant constructors used for
specializing a quantified declaration. -/
def liveConstant : Kind → Ty → Ty
  | .star, a => a
  | .arr k j, a => .abs k (liveConstant j (a.rename Nat.succ))

theorem liveConstant_kind (hk : F1.FirstKind k) (ha : F1.HasKind d a .star) :
    F1.HasKind d (liveConstant k a) k := by
  induction k generalizing d a with
  | star => exact ha
  | arr i k _ ih =>
    cases i with
    | star =>
      letI : F1.FirstKind k := ⟨by simpa [F1.firstKind] using hk.ok⟩
      exact .abs (ih inferInstance
        (F1.Boundary.kind_rename ha (fun pos => pos)))
    | arr => cases hk.ok

theorem applyBottom_kind (hk : F1.FirstKind k) (hh : F1.HasKind d h k) :
    F1.HasKind d (applyBottom k h) .star := by
  induction k generalizing h with
  | star => exact hh
  | arr i k _ ih =>
    cases i with
    | star =>
      letI : F1.FirstKind k := ⟨by simpa [F1.firstKind] using hk.ok⟩
      exact ih inferInstance (.app hh (.all (.var rfl)))
    | arr => cases hk.ok

private theorem liveConstant_subst (k : Kind) (a : Ty) (s : Nat → Ty) :
    (liveConstant k a).subst s = liveConstant k (a.subst s) := by
  induction k generalizing a s with
  | star => rfl
  | arr q j _ ihj =>
    simp only [liveConstant, Ty.subst]
    rw [ihj (a := a.rename Nat.succ) (s := liftSub s)]
    congr 1
    rw [ConversionCore.tySR, ConversionCore.tyRS]
    rfl

private theorem applied {h : Ty} {σ : Nat → Ty} (hk : F1.FirstKind k)
    (cv : Conv (h.subst σ) (liveConstant k a)) :
    Conv ((applyBottom k h).subst σ) a := by
  induction k generalizing h with
  | star => exact cv
  | arr i k _ ih =>
    cases i with
    | star =>
      apply ih (h := .app h bottom) ⟨by simpa [F1.firstKind] using hk.ok⟩
      have beta : Conv (.app (liveConstant (.arr .star k) a) bottom)
          ((liveConstant k (a.rename Nat.succ)).subst (FiniteClients.oneSub bottom)) := .beta
      rw [liveConstant_subst,StateTransition.drop_rename] at beta
      exact (Conv.app cv .refl).trans beta
    | arr => cases hk.ok

theorem slot_conversion {σ : Nat → Ty} (hk : F1.FirstKind k)
    (eq : σ i = liveConstant k a) :
    Conv ((applyBottom k (.var i)).subst σ) a :=
  applied hk (by rw [Ty.subst,eq]; exact .refl)

private theorem produce (fr : F1.FirstContext (k :: rest)) :
    ∃ p, F1.HasKind d p .star ∧ Has (k :: rest) p ∧
      ∀ g, F1.HasType d g Term.selfApp (.arr p p) := by
  letI : F1.FirstKind k := fr.1
  let x := applyBottom k (.var 0)
  let p := quantify (k :: rest) (.arr x x)
  have kx : F1.HasKind ((k :: rest) ++ d) x .star :=
    applyBottom_kind fr.1 (.var rfl)
  have kp : F1.HasKind d p .star := quant_kind fr (.arr kx kx)
  refine ⟨p,kp,⟨x,x,.refl⟩,?_⟩
  intro g
  have y : F1.HasType d (p :: g) (.var 0) p := .var rfl kp
  have args := SimultaneousInputs.FirstArguments.cons (liveConstant_kind fr.1 kp)
    (VacuousPrefix.fillers rest fr.2)
  have raw := VectorFamilies.specialize_prefix_dep fr args (.arr kx kx) y
  have op : F1.HasType d (p :: g) (.var 0) (.arr p p) := by
    apply F1.HasType.conv raw _ (.arr kp kp)
    apply ConversionReflection.reflect_conv (F1.Boundary.typing_is_proper raw) (.arr kp kp)
    exact .arr (slot_conversion (a := p) fr.1 rfl) (slot_conversion (a := p) fr.1 rfl)
  exact .lam kp (.app op y)

/-- The input type is fixed before choosing the term environment. -/
theorem input (fr : F1.FirstContext r) (ne : r ≠ []) :
    ∃ t, F1.HasKind d t .star ∧ Pair r t t ∧ ∀ g, F1.HasType d g Term.selfApp t := by
  cases r with
  | nil => contradiction
  | cons k rest =>
    obtain ⟨p,kp,hp,typed⟩ := produce (d := d) fr
    let r := k :: rest
    have hs : Has r (renameDepth r.length p) := by
      rw [shift_eq,← ConversionNormal.substVarRename]
      exact hp.sub _
    refine ⟨_,VacuousPrefix.kind r fr (.arr kp kp),⟨_,renameDepth r.length p,?_,hs⟩,
      fun g => VacuousPrefix.add r fr (typed g)⟩
    simp only [VacuousPrefix.wrap,shift_eq,Ty.rename]
    exact .refl

end FrontierResearch.Lowering.ProbeSelfInput
