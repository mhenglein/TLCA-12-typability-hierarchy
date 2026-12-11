import FrontierResearch.Lowering.ProperEta

/-! A mixed interface represents the fixed call H I by a proper variable A
and the type-dependent call H (λZ.X) by S X. The two ordinary variables are
bound together where the source binds H. -/
namespace FrontierResearch.Lowering.MixedSchemeTransport
open Problem5 Problem5.Omega ConversionCore

/-- The context of the body is S,A,tail. Both meanings use the same H. -/
def interpret : Nat → Ty
  | 0 => ConstantQueries.backwardHead (.var 0)
  | 1 => .app (.var 0) Conversion.identity
  | i + 2 => .var (i + 1)

def slots (b : Ty) : Ty := .all .star (.all Rigid.unary b)
def source (b : Ty) : Ty := .all Rigid.high (b.subst interpret)

theorem valid (d : List Kind) :
    LocalSubstitution.Valid (Rigid.unary :: .star :: d) (Rigid.high :: d) interpret := by
  intro i k hi
  cases i with
  | zero =>
    cases hi
    exact .abs (.app (.var (i := 1) rfl) (.abs (.var (i := 1) rfl)))
  | succ i =>
    cases i with
    | zero =>
      cases hi
      exact .app (.var rfl) (.abs (.var rfl))
    | succ i => exact .var (i := i + 1) hi

/-- At unary kind the two-slot interpretation merges the bare S with its
eta expansion. A trace checker that needs reflection at every kind cannot
use this substitution directly. -/
theorem unary_collision (tail : List Kind) :
    F1.HasKind (Rigid.unary :: .star :: tail) (.var 0) Rigid.unary ∧
    F1.HasKind (Rigid.unary :: .star :: tail) ProperEta.etaExpansion Rigid.unary ∧
    Conv ((Ty.var 0).subst interpret) (ProperEta.etaExpansion.subst interpret) ∧
    ¬ Conv (.var 0) ProperEta.etaExpansion := by
  refine ⟨.var rfl, .abs (.app (.var rfl) (.var rfl)), ?_, ProperEta.bare_s_not_convertible⟩
  exact (ConversionKeys.passes_conv 1 (ProperEta.etaExpansion.subst interpret)).sym

/-- Substituting for any outer variables commutes with interpreting the two
slots, even when the argument contains free variables or another mixed scheme. -/
theorem source_subst (b : Ty) (s : Nat → Ty) :
    (source b).subst s = source (b.subst (liftSub (liftSub s))) := by
  unfold source
  simp only [Ty.subst,tySS]
  congr 2
  funext i
  cases i with
  | zero => rfl
  | succ i =>
    cases i with
    | zero => rfl
    | succ i =>
      change (s i).rename Nat.succ = (((s i).rename Nat.succ).rename Nat.succ).subst interpret
      rw [tySR,tySR,← ConversionNormal.substVarRename]
      rfl

private theorem open_slots (b : Ty) :
    instantiate ((b.rename (upRen (upRen Nat.succ))).subst
      (liftSub (FiniteClients.oneSub (interpret 1)))) (interpret 0) = b.subst interpret := by
  unfold instantiate
  rw [tySS,tySR]
  congr 1
  funext i
  cases i with
  | zero => rfl
  | succ i => cases i <;> rfl

/-- At any occurrence, the two ordinary slots can recover a locally bound
higher-order scheme in Fω. The term, term context and outer kind context stay fixed. -/
theorem recover (h : HasType d g m (slots b)) : HasType d g m (source b) := by
  have weak := PointwiseSource.under_binder h Rigid.high
  have fixed := valid d (i := 1) (j := .star) rfl
  have family := valid d (i := 0) (j := Rigid.unary) rfl
  apply HasType.gen
  rw [← open_slots b]
  exact .inst (.inst weak fixed) family

/-- The same raw identity transmits one ordinary instance across the shared
inner universal on both sides, for every first-order body and actual argument. -/
theorem pass_instance [F1.FirstKind q]
    (kb : F1.HasKind (Rigid.unary :: .star :: q :: d) b .star)
    (kx : F1.HasKind d x q) :
    let next := b.subst (liftSub (liftSub (FiniteClients.oneSub x)))
    HasType d [] Term.identity (.arr (.all q (source b)) (source next)) ∧
    F1.HasType d [] Term.identity (.arr (.all q (slots b)) (slots next)) := by
  dsimp only
  have src : HasKind (q :: d) (source b) .star :=
    .all (LocalKinding.kind_subst (F1.Embedding.hasKind_embed kb) (valid _))
  have low : F1.HasKind (q :: d) (slots b) .star := .all (.all kb)
  constructor
  · apply HasType.lam (.all src)
    rw [← source_subst]
    exact .inst (.var rfl (.all src)) (F1.Embedding.hasKind_embed kx)
  · exact .lam (.all low) (.inst (.var rfl (.all low)) kx)

end FrontierResearch.Lowering.MixedSchemeTransport

