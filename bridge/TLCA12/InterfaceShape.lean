import TLCA12.InterfaceFlow

/-!
Read a proper type after constructor beta-normalization. Recurse through
arrows only. A neutral head is opaque, even if its arguments quantify.
-/
namespace TLCA12.Interface
open FomegaCollapse Network

variable {K : List Kind} {j k : Kind}

/-- The test is applied to a normal form. True means some quantifier can
be reached from the root by taking zero or more arrow branches. -/
def exposed : {K : List Kind} → Con K .star → Bool
  | _, .all .. => true
  | _, .arr a b => exposed a || exposed b
  | _, _ => false

/-- For a type passing the test, every node of the visible arrow tree
receives one block. All neutral leaves use a common base variable. -/
def decorate : {K : List Kind} → Con K .star → Tree
  | _, .arr a b => .blk (.arr (decorate a) (decorate b))
  | _, _ => .blk .base

private theorem baseApply (a : Con K j) :
    (model.space (.arr j k)).pt Dim.id Dim.id (model.eval a (model.baseEnv K)) =
      (model.space k).pt Dim.id := by
  have h := model.eval_ok a (model.baseOk K)
  rw [model.pi]
  simp only [Fam.pi]
  exact ite_eq_left h

private theorem neutral {j k : Kind} {f : Con K (.arr j k)} (safe : Spine.Safe 0 f)
    (notLam : ¬ Spine.Head f) :
    model.eval f (model.baseEnv K) = (model.space _).pt Dim.id := by
  cases hf : f with
  | var => rfl
  | lam => rw [hf] at notLam; exact False.elim (notLam trivial)
  | ap g b =>
    rw [hf] at safe
    have e : ¬ Spine.Head g :=
      fun h => Nat.not_succ_le_zero _ (Nat.max_le.mp (safe.2.2 h)).1
    rw [Frame.eval,neutral (f := g) safe.1 e]
    exact baseApply b
termination_by sizeOf f
decreasing_by all_goals subst_vars; simp_wf; omega

theorem observed {a : Con K .star} (safe : Spine.Safe 0 a)
    (clearType : exposed a = false) (u : Dim) (x n : Point) :
    (model.den a (model.baseEnv K)).observe u x n = decorate a := by
  cases ha : a with
  | var => simp only [decorate]; rfl
  | all => simp [ha,exposed] at clearType
  | ap f b =>
    rw [ha] at safe
    unfold Frame.den
    have e : ¬ Spine.Head f :=
      fun h => Nat.not_succ_le_zero _ (Nat.max_le.mp (safe.2.2 h)).1
    rw [Frame.eval,neutral safe.1 e,baseApply]
    simp only [decorate]
    rfl
  | arr a b =>
    rw [ha] at safe clearType
    rw [exposed] at clearType
    have ht := Bool.or_eq_false_iff.mp clearType
    rw [Frame.den_arr]
    rw [Form.observe, decorate]
    simp only [Form.arr, Form.arrRead]
    congr 2
    · exact observed safe.1 ht.1 _ _ _
    · exact observed safe.2 ht.2 _ _ _
termination_by sizeOf a
decreasing_by all_goals subst_vars; simp_wf; omega

/-- Constructor arguments under a neutral head are unrestricted.
Comparison is at the unique normal form of the source constructor. -/
theorem shape {a : Con K .star} (clearType : exposed (Spine.nf a) = false)
    (u : Dim) (x n : Point) :
    (model.den a (model.baseEnv K)).observe u x n = decorate (Spine.nf a) := by
  rw [model.den_conv (Spine.conv_nf a) (model.baseOk K)]
  exact observed (Spine.normal_nf a) clearType u x n

theorem rigid {a : Con K .star} (h : exposed (Spine.nf a) = false) :
    Rigid (model.den a (model.baseEnv K)) := by
  intro x y z w
  exact (shape h _ _ _).trans (shape h _ _ _).symm

end TLCA12.Interface
