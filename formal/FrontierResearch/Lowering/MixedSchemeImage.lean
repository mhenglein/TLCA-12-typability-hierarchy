import FrontierResearch.Lowering.MixedProbe

/-! Recognize the simultaneous interpretation A := H I, S X := H (λZ.X).
Testing H on a fresh proper variable V marks the fixed call by S V. -/
namespace FrontierResearch.Lowering.MixedSchemeImage
open Problem5 Problem5.Omega ConversionCore ConversionNormal MixedSchemeTransport

/-- The context keeps its length. The old A position now names the fresh V. -/
private def mark (depth i : Nat) : Ty :=
  if i = depth + 1 then .app (.var depth) (.var (depth + 1)) else .var i

private theorem lift_mark (d : Nat) : liftSub (mark d) = mark (d+1) := by
  funext i
  cases i with
  | zero => rfl
  | succ i =>
    by_cases h : i = d+1
    · subst i; simp [mark,liftSub,Ty.rename]
    · simp [mark,liftSub,Ty.rename,h]

private def unmark (d : Nat) : Ty → Ty
  | .var i => .var i
  | .arr a b => .arr (unmark d a) (unmark d b)
  | .all q b => .all q (unmark (d+1) b)
  | .abs q b => .abs q (unmark (d+1) b)
  | .app f x =>
    if f = .var d ∧ x = .var (d+1) then .var (d+1)
    else .app (unmark d f) (unmark d x)

private theorem no_bare_marker (x : Ty) (d : Nat) : x.subst (mark d) ≠ .var (d+1) := by
  cases x with
  | var i => by_cases h : i = d+1 <;> simp [Ty.subst,mark,h]
  | arr | all | abs | app => simp [Ty.subst]

private theorem unmark_mark (b : Ty) (d : Nat) : unmark d (b.subst (mark d)) = b := by
  induction b generalizing d with
  | var i => by_cases h : i = d+1 <;> simp [Ty.subst,mark,h,unmark]
  | arr _ _ ih il => simp only [Ty.subst,unmark,ih,il]
  | all _ _ ih | abs _ _ ih => simp only [Ty.subst,unmark,lift_mark,ih]
  | app f x ih il => simp [Ty.subst,unmark,no_bare_marker x d,ih,il]

private theorem normal_mark (hk : HasKind ctx b k) (hn : BetaNormal b) :
    BetaNormal (b.subst (mark d)) := by
  apply LocalSubstitution.normal_sub hn hk
  intro i j _
  by_cases h : i = d+1
  · simp only [mark,h,if_true]
    exact ⟨.app .var .var (fun _ _ bad => by cases bad), fun _ _ _ bad => by cases bad⟩
  · simp only [mark,h,if_false]
    exact ⟨.var,fun _ _ _ bad => by cases bad⟩


/-- The one-fixed-input instance of the shared probe. -/
def specification (tail : List Kind) : MixedProbe.Data tail where
  rest := .star :: tail
  interpret := interpret
  valid := valid tail
  mark := mark
  unmark := unmark
  lift_mark := lift_mark
  unmark_mark := unmark_mark
  normal_mark := normal_mark
  measured i := by
    cases i with
    | zero => exact ConversionKeys.passes_conv 3 _
    | succ j =>
      cases j with
      | zero => exact ConversionKeys.passes_conv 2 _
      | succ _ => exact .refl
  eta_head := ConversionKeys.passes_conv 1 _

private abbrev lifted := FiniteClients.liftSubN

/-- Decode a kinded source by normalizing after the fresh probe. The local
prefix may bind its own types and constructors above the shared H. -/
def candidate (pre : List Kind) (ka : HasKind (pre ++ Rigid.high :: tail) a k) : Ty :=
  unmark pre.length (ConversionKeys.key (MixedProbe.probe_kind pre ka)).val

/-- At proper kind, decoding recovers the original interface up to beta. -/
theorem recovers (pre : List Kind)
    (kb : F1.HasKind (pre ++ Rigid.unary :: .star :: tail) b .star)
    (ka : HasKind (pre ++ Rigid.high :: tail) a .star)
    (eq : Conv (b.subst (lifted pre.length interpret)) a) : Conv (candidate pre ka) b :=
  MixedProbe.recovers (specification tail) pre kb ka eq

/-- The observation map reflects equality at every proper result type, also
below binders. The unary collision in MixedSchemeTransport shows the limit. -/
theorem reflects (pre : List Kind)
    (kx : F1.HasKind (pre ++ Rigid.unary :: .star :: tail) x .star)
    (ky : F1.HasKind (pre ++ Rigid.unary :: .star :: tail) y .star) :
    Conv (x.subst (lifted pre.length interpret)) (y.subst (lifted pre.length interpret)) ↔ Conv x y :=
  MixedProbe.reflects (specification tail) pre kx ky

/-- Check the candidate's kind and the normal form of its reinterpreted type. -/
def accepts (pre : List Kind) (ka : HasKind (pre ++ Rigid.high :: tail) a k) : Bool :=
  MixedProbe.accepts (specification tail) pre ka

/-- A passing test returns this particular well-kinded representative. -/
theorem candidate_correct (pre : List Kind) (ka : HasKind (pre ++ Rigid.high :: tail) a k)
    (ok : accepts pre ka = true) :
    F1.HasKind (pre ++ Rigid.unary :: .star :: tail) (candidate pre ka) k ∧
      Conv ((candidate pre ka).subst (lifted pre.length interpret)) a :=
  MixedProbe.candidate_correct (specification tail) pre ka ok

/-- Membership in the image is decidable at every kind. At function kind,
two representatives may have the same image, but one representative suffices. -/
theorem accepts_iff (pre : List Kind) (ka : HasKind (pre ++ Rigid.high :: tail) a k) :
    accepts pre ka = true ↔ ∃ b, F1.HasKind (pre ++ Rigid.unary :: .star :: tail) b k ∧
      Conv (b.subst (lifted pre.length interpret)) a :=
  MixedProbe.accepts_iff (specification tail) pre ka

end FrontierResearch.Lowering.MixedSchemeImage
