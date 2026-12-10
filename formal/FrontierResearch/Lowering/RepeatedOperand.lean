import FrontierResearch.Lowering.UnaryRigidity
import FrontierResearch.Lowering.ConstantConstructorJoin
import FrontierResearch.Lowering.ConstructorSource

/-! When an operand always supplies an endofunction, the actual source
typing links a collision of G on the input tests to its two output tests. -/
namespace FrontierResearch.Lowering.RepeatedOperand

open Problem5 Problem5.Omega FiniteClients OpenObservations DomainHeads
open ConstantConstructorJoin

theorem fill_pair (k a b : Ty) :
    (pair a b).subst (prefixSub [k]) = .arr (.app k a) (.app k b) := by
  have sub : prefixSub [k] = oneSub k := by funext i; cases i <;> rfl
  rw [sub]
  change Ty.arr (.app k ((a.rename Nat.succ).subst (oneSub k)))
    (.app k ((b.rename Nat.succ).subst (oneSub k))) = _
  rw [StateTransition.drop_rename,StateTransition.drop_rename]

/-- Recover the operator's unary constructor and the operand's full list
of arguments from a single typing. Each list is chosen once for both ends
of its arrow. The operator also fixes both ends of the result. -/
theorem operand_instances (src : HasType d [] (F1.Q010.numeral 1)
    (.arr (op a b p q) (.arr (quantify ys (.arr v w)) (.arr x z)))) :
    ∃ k vs, HasKind d k Rigid.unary ∧ Arguments d ys vs ∧
      Conv (.app k a) (v.subst (prefixSub vs)) ∧
      Conv (.app k b) (w.subst (prefixSub vs)) ∧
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
    obtain ⟨vs,av,left,right⟩ := ConstructorSource.read_operator (ks := ys) (dom := v) (cod := w)
      (by rfl) argument
    have core := HasType.conv (HasType.var (i := 0) (g := [Ty.arr (.app k p) (.app k q)]) rfl kr)
      cod (LocalTrace.right (LocalKinding.proper fn))
    have result := SharedLookup.applyUse (LookupNormalForm.of_hasType read rfl rfl) core
    obtain ⟨outL,outR⟩ := RigidAtoms.conv_arr_parts (SharedLookupExamples.arrow_lookup result)
    exact ⟨k,vs,kk,av,left.sym,right.sym,outL,outR⟩

/-- For an operand with a repeated body, the operator's two input probes
must agree, whatever argument list the operand uses. -/
theorem observations (src : HasType d [] (F1.Q010.numeral 1)
    (.arr (op a b p q) (.arr (quantify ys (.arr v v)) (.arr x z)))) :
    ∃ k, HasKind d k Rigid.unary ∧ Conv (.app k a) (.app k b) ∧
      Conv (.app k p) x ∧ Conv (.app k q) z := by
  obtain ⟨k,_,kk,_,left,right,outL,outR⟩ := operand_instances src
  exact ⟨k,kk,left.trans right.sym,outL,outR⟩

/-- Distinct observed outputs force the two operator input probes to agree.
This holds in the original context even when higher-order variables are free. -/
theorem distinct_outputs (ha : HasKind d a .star) (hb : HasKind d b .star)
    (diff : ¬ Conv x z) (src : HasType d [] (F1.Q010.numeral 1)
    (.arr (op a b p q) (.arr (quantify ys (.arr v v)) (.arr x z)))) :
    Conv a b ∧ ∃ k, HasKind d k Rigid.unary ∧ Conv (.app k p) x ∧ Conv (.app k q) z := by
  obtain ⟨k,kk,merged,left,right⟩ := observations src
  have sep : ¬ Conv (.app k p) (.app k q) := fun eq => diff (left.sym.trans (eq.trans right))
  exact ⟨(UnaryRigidity.nonconstant_iff_inputs kk sep ha hb).mp merged, k,kk,left,right⟩


/-- Both polymorphic operands accept the closed identity, and the requested
output U→V has a closed inhabitant. The exact combined type of E is still
impossible: the independently quantified operand always supplies Y W→Y W,
whereas the result would distinguish U from V. -/
theorem independently_inhabited_rejection :
    let U := Rigid.unitTy
    let V := Ty.arr U U
    let W := Ty.arr V V
    F1.HasType [] [] Term.identity (op U V U V) ∧
    F1.HasType [] [] Term.identity (arg W W) ∧
    F1.HasType [] [] (.lam Term.identity) (.arr U V) ∧
    ¬ HasType [] [] (F1.Q010.numeral 1) (.arr (op U V U V) (.arr (arg W W) (.arr U V))) := by
  dsimp only
  have ku : F1.HasKind [] Rigid.unitTy .star := .all (.arr (.var rfl) (.var rfl))
  have kv := F1.HasKind.arr ku ku
  have kw := F1.HasKind.arr kv kv
  have controls := applied_identities ku kv kw ku
  have separate : ¬ Conv Rigid.unitTy (.arr Rigid.unitTy Rigid.unitTy) :=
    fun eq => NormalInversion.arrow_not_all eq.sym
  refine ⟨controls.1, controls.2.1, .lam ku (.lam ku (.var rfl ku)), fun h => ?_⟩
  exact separate (distinct_outputs (F1.Embedding.hasKind_embed ku) (F1.Embedding.hasKind_embed kv)
    separate (ys := [Rigid.unary]) h).1


/-- An occurrence of the bound unary variable at a test forces that test
to be a proper type already in the surrounding unshifted context. -/
theorem test_kind (h : HasKind (Rigid.unary :: d)
    (.app (.var 0) (a.rename Nat.succ)) .star) : HasKind d a .star := by
  cases h with
  | app fn arg =>
    cases fn with
    | var atZero =>
      cases atZero
      have ident : HasKind d (.abs .star (.var 0)) Rigid.unary := .abs (.var rfl)
      have raw := LocalKinding.kind_subst arg (LocalSubstitution.single_valid ident)
      rwa [StateTransition.drop_rename] at raw

/-- The seven kinding premises for the two-quantifier criterion can all be
recovered from the original source typing. -/
theorem source_kinds (src : HasType d [] (F1.Q010.numeral 1)
    (.arr (op a b p q) (.arr (arg c c) (.arr x z)))) :
    HasKind d a .star ∧ HasKind d b .star ∧ HasKind d c .star ∧
    HasKind d p .star ∧ HasKind d q .star ∧ HasKind d x .star ∧ HasKind d z .star := by
  have kh := LocalKinding.proper src
  have kf := LocalTrace.unAll (LocalTrace.left kh)
  have kin := LocalTrace.left kf
  have kout := LocalTrace.right kf
  have rest := LocalTrace.right kh
  have ky := LocalTrace.unAll (LocalTrace.left rest)
  have kr := LocalTrace.right rest
  exact ⟨test_kind (LocalTrace.left kin),test_kind (LocalTrace.right kin),
    test_kind (LocalTrace.left ky),test_kind (LocalTrace.left kout),
    test_kind (LocalTrace.right kout),LocalTrace.left kr,LocalTrace.right kr⟩

end FrontierResearch.Lowering.RepeatedOperand
