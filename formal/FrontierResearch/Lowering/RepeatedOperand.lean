import FrontierResearch.Lowering.UnaryRigidity
import FrontierResearch.Lowering.ConstantConstructorJoin
import FrontierResearch.Lowering.ConstructorSource

/-! When an operand always supplies an endofunction, the actual source
typing links a collision of G on the input tests to its two output tests. -/
namespace FrontierResearch.Lowering.RepeatedOperand

open Problem5 Problem5.Omega FiniteClients OpenObservations DomainHeads
open ConstantConstructorJoin

private theorem fill_pair (k a b : Ty) :
    (pair a b).subst (prefixSub [k]) = .arr (.app k a) (.app k b) := by
  have sub : prefixSub [k] = oneSub k := by funext i; cases i <;> rfl
  rw [sub]
  change Ty.arr (.app k ((a.rename Nat.succ).subst (oneSub k)))
    (.app k ((b.rename Nat.succ).subst (oneSub k))) = _
  rw [StateTransition.drop_rename,StateTransition.drop_rename]

/-- The operand can quantify an arbitrary number of arbitrary kinds, with
any template B on both sides of its arrow. An actual typing of E forces one
unary G to merge A,B and simultaneously realize its two prescribed outputs. -/
theorem observations (src : HasType d [] (F1.Q010.numeral 1)
    (.arr (op a b p q) (.arr (quantify ys (.arr v v)) (.arr x z)))) :
    ∃ k, HasKind d k Rigid.unary ∧ Conv (.app k a) (.app k b) ∧
      Conv (.app k p) x ∧ Conv (.app k q) z := by
  have allk := LocalKinding.proper src
  have kf := LocalTrace.left allk
  have rest := LocalTrace.right allk
  have karg := LocalTrace.left rest
  have top := IdentityLookup.body_at_arrow src (by simp) kf rest
  have inner := IdentityLookup.body_at_arrow top (by simpa using kf) karg (LocalTrace.right rest)
  obtain ⟨a',b',fn,operand,read⟩ := ApplicationResultRead.at_arrow.mp inner
  obtain ⟨ks,args,dom,cod⟩ := ConstructorSource.read_operator (ks := [Rigid.unary])
    (dom := pair a b) (cod := pair p q) (by rfl) fn
  cases args with
  | cons kk tail =>
    cases tail
    rename_i k
    have h := DomainHeads.Arguments.apply (b := .arr (pair a b) (pair p q))
      (ks := [Rigid.unary]) (.cons kk .nil)
      (HasType.var (i := 0) (g := [op a b p q]) rfl kf)
    have kd := LocalTrace.left (LocalKinding.proper h)
    have kr := LocalTrace.right (LocalKinding.proper h)
    change HasKind d ((pair a b).subst (prefixSub [k])) .star at kd
    change HasKind d ((pair p q).subst (prefixSub [k])) .star at kr
    rw [fill_pair] at dom cod kd kr
    have argument := HasType.conv operand dom.sym kd
    obtain ⟨_,_,left,right⟩ := ConstructorSource.read_operator (ks := ys) (dom := v) (cod := v)
      (by rfl) argument
    have core := HasType.conv (HasType.var (i := 0) (g := [Ty.arr (.app k p) (.app k q)]) rfl kr)
      cod (LocalTrace.right (LocalKinding.proper fn))
    have result := SharedLookup.applyUse (LookupNormalForm.of_hasType read rfl rfl) core
    obtain ⟨outL,outR⟩ := RigidAtoms.conv_arr_parts (SharedLookupExamples.arrow_lookup result)
    exact ⟨k,kk,left.sym.trans right,outL,outR⟩

/-- Distinct observed outputs force the two operator input probes to agree.
This holds in the original context even when higher-order variables are free. -/
theorem distinct_outputs (ha : HasKind d a .star) (hb : HasKind d b .star)
    (diff : ¬ Conv x z) (src : HasType d [] (F1.Q010.numeral 1)
    (.arr (op a b p q) (.arr (quantify ys (.arr v v)) (.arr x z)))) :
    Conv a b ∧ ∃ k, HasKind d k Rigid.unary ∧ Conv (.app k p) x ∧ Conv (.app k q) z := by
  obtain ⟨k,kk,merged,left,right⟩ := observations src
  have sep : ¬ Conv (.app k p) (.app k q) := fun eq => diff (left.sym.trans (eq.trans right))
  exact ⟨(UnaryRigidity.nonconstant_iff_inputs kk sep ha hb).mp merged, k,kk,left,right⟩

end FrontierResearch.Lowering.RepeatedOperand
