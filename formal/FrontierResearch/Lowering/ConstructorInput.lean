import FrontierResearch.Lowering.UnaryInterface
import FrontierResearch.Lowering.ConstructorWitness

/-! The input consumed by an actual application can be read in the
original contexts even if its result later gains or loses quantifiers. -/
namespace FrontierResearch.Lowering.ConstructorInput

open Problem5 Problem5.Omega FiniteClients OpenObservations DomainHeads

/-- One instantiation fits both operand endpoints. The final result z
and the operator's result template may have any outer head. -/
theorem from_numeral (src : HasType d [] (F1.Q010.numeral 1)
    (.arr (quantify ks (.arr (.arr l r) cod)) (.arr (.arr p q) z))) :
    ∃ vs, Arguments d ks vs ∧ Conv (l.subst (prefixSub vs)) p ∧
      Conv (r.subst (prefixSub vs)) q := by
  have k := LocalKinding.proper src
  have kf := LocalTrace.left k
  have rest := LocalTrace.right k
  have kx := LocalTrace.left rest
  have outer := IdentityLookup.body_at_arrow src (by simp) kf rest
  have inner := IdentityLookup.body_at_arrow outer (by simpa using kf) kx (LocalTrace.right rest)
  obtain ⟨a,b,op,arg⟩ := ApplicationResultRead.operands inner
  obtain ⟨vs,args,dom,_⟩ := ConstructorSource.read_operator
    (ks := ks) (dom := .arr l r) (cod := cod) (by rfl) op
  have opened := args.apply (b := .arr (.arr l r) cod)
    (HasType.var (i := 0) (g := [quantify ks (.arr (.arr l r) cod)]) rfl kf)
  have argOne := (SharedLookup.slot_iff kx (i := 0) (by rfl)).mp arg
  have cv := SharedLookupExamples.arrow_lookup
    (HasType.conv argOne dom.sym (LocalTrace.left (LocalKinding.proper opened)))
  obtain ⟨eqL,eqR⟩ := RigidAtoms.conv_arr_parts cv.sym
  exact ⟨vs,args,eqL,eqR⟩

/-- Exact criterion for an unrelated operand X→Y to work at the two tests
A,B of the operator. R may be polymorphic. -/
theorem unary_iff (ha : HasKind d a .star) (hb : HasKind d b .star)
    (hr : HasKind d r .star) (kx : HasKind d x .star) (ky : HasKind d y .star) :
    HasType d [] (F1.Q010.numeral 1) (UnaryInterface.requested a b r x y) ↔
      ∃ k, HasKind d k Rigid.unary ∧ Conv (.app k a) x ∧ Conv (.app k b) y := by
  constructor
  · intro src
    obtain ⟨vs,args,left,right⟩ := from_numeral (ks := [Rigid.unary])
      (l := .app (.var 0) (a.rename Nat.succ)) (r := .app (.var 0) (b.rename Nat.succ))
      (cod := r.rename Nat.succ) src
    cases args with
    | cons kk tail =>
      cases tail
      rename_i k
      have sub : prefixSub [k] = oneSub k := by funext i; cases i <;> rfl
      rw [sub] at left right
      change Conv (.app k ((a.rename Nat.succ).subst (oneSub k))) x at left
      change Conv (.app k ((b.rename Nat.succ).subst (oneSub k))) y at right
      rw [StateTransition.drop_rename] at left right
      exact ⟨k,kk,left,right⟩
  · rintro ⟨k,kk,left,right⟩
    exact open_prefix (UnaryInterface.all_clients kk ha hb hr left right kx ky).1

/-- Recover the witness from the source itself, then reuse a fixed F₁
declaration for every caller. The caller's kind context is independently chosen. -/
theorem uniform_from_typing (ha : HasKind outer a .star) (hb : HasKind outer b .star)
    (src : HasType [] [] (F1.Q010.numeral 1) (quantify outer (UnaryInterface.requested a b r x y))) :
    ∀ {d t}, F1.FirstContext d → F1.HasKind d t .star →
      HasType d [quantify outer (UnaryInterface.requested a b r x y)] (.var 0) t →
      F1.HasType d [UnaryInterface.declaration] (.var 0) t := by
  have actual := open_prefix src
  have rest := LocalTrace.right (LocalKinding.proper actual)
  have operand := LocalTrace.left rest
  obtain ⟨k,hk,l,r'⟩ := (unary_iff ha hb (LocalTrace.right rest)
    (LocalTrace.left operand) (LocalTrace.right operand)).mp actual
  intro d t ctx kt use
  exact (UnaryInterface.all_clients hk ha hb (LocalTrace.right rest) l r'
    (LocalTrace.left operand) (LocalTrace.right operand)).2 ctx kt use

end FrontierResearch.Lowering.ConstructorInput
