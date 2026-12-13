import TLCA12.Interface

/-!
Apply the same observation to a single, arbitrary term. No eta expansion
is necessary. Only the *outermost* unused block is removed.
-/
namespace TLCA12.Interface
open FomegaCollapse Network

variable {K : List Kind} {a b : Con K .star} {m : Tm}

theorem decorate_act (a : Con K .star) (u : Dim) : (decorate a).act u = decorate a := by
  cases e : a with
  | arr a b =>
    simp only [decorate, Tree.act, decorate_act a, decorate_act b]
  | var | ap | all => simp only [decorate, Tree.act]
termination_by sizeOf a
decreasing_by all_goals subst_vars; simp_wf; omega

theorem closedShape (src : Omega [] m a) (h : exposed (Spine.nf a) = false) :
    Good [] m (decorate (Spine.nf a)) := by
  obtain ⟨_,win⟩ := src.interpret
  have ok := model.baseOk K
  obtain ⟨_,real⟩ := model.den_ok a ok
  have hp : Gam.pOk (model.ctx [] (model.baseEnv K)) [] := Gam.pOk_nil.mpr rfl
  have ht := win.sound ok hp (real.neg.tr.pt_ok _)
  rw [shape h] at ht
  exact ht

/-- The two original arrow components can be different. Every visible subtree
that occurs on both sides is translated by the very same function. -/
theorem arrow (src : Omega [] m (.arr a b))
    (ha : exposed (Spine.nf a) = false) (hb : exposed (Spine.nf b) = false) :
    Good [] m (.arr (decorate (Spine.nf a)) (decorate (Spine.nf b))) := by
  have ht := closedShape src (by simp [exposed,ha,hb])
  apply Good.vac
  simp only [Spine.nf_arr,decorate] at ht
  simpa only [Tree.act, decorate_act] using ht

theorem endomorphism (src : Omega [] m (.arr a a))
    (h : exposed (Spine.nf a) = false) : EndAt 1 m := by
  obtain ⟨k,hk⟩ := arrow src h h
  refine ⟨[.star],Target.read Target.singletonNames
    (Target.eval k (decorate (Spine.nf a)) Target.initial),?_⟩
  exact (hk k (Nat.le_refl _) Target.initial).has.toRanked Target.singletonNames

/-- A necessary condition on every possible endotype of Peng's separators
from the second level up, regardless of the order of the derivation. -/
theorem witnessNeedsQuantifier {r : Nat} (hr : 1 ≤ r)
    (src : Omega [] (Tm.witness r) (.arr a a)) :
    exposed (Spine.nf a) = true := by
  cases e : exposed (Spine.nf a) with
  | true => rfl
  | false =>
    exact False.elim (Nat.not_lt_of_ge hr ((witness_exact_order r 1).mp (endomorphism src e)))

end TLCA12.Interface
