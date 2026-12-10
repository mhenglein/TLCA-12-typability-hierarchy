import FrontierResearch.Lowering.ApplicationDependency

/-! A typed dependency between the two instantiations at f x.
Both bound variables are proper types. The unary constructors may depend
on higher-order variables in the original declaration. -/
namespace FrontierResearch.Lowering.ApplicationFactorization

open Problem5 Problem5.Omega OpenObservations FiniteClients DomainHeads ConversionKeys

private abbrev κ := Rigid.unary
private abbrev kinds := [Kind.star, κ, κ, κ]
private abbrev operator := Ty.all .star (.arr (.app (.var 4) (.var 0)) (.app (.var 2) (.var 0)))
private abbrev operand := Ty.all .star (.app (.var 4) (.app (.var 3) (.var 0)))
private abbrev template := Ty.arr operator (.arr operand (.app (.var 1) (.app (.var 2) (.var 0))))

/-- The shared input constructor D, dependency V, output constructor R
and witness A determine both argument positions and the final result. -/
def body (D V R A : Ty) := template.subst (prefixSub [A,R,V,D])

/-- ∀D V R A. (∀Y.D Y → R Y) → (∀X.D (V X)) → R (V A). -/
def declaration := quantify kinds template

theorem supplier : F1.HasType [] [] (F1.Q010.numeral 1) declaration := by
  have op : F1.HasKind kinds operator .star :=
    .all (.arr (.app (.var rfl) (.var rfl)) (.app (.var rfl) (.var rfl)))
  have arg : F1.HasKind kinds operand .star :=
    .all (.app (.var rfl) (.app (.var rfl) (.var rfl)))
  have kw : F1.HasKind kinds (.var 0) .star := .var rfl
  have input : F1.HasKind kinds (.app (.var 2) (.var 0)) .star := .app (.var rfl) kw
  have f := F1.HasType.var (i := 1) (g := [operand,operator]) rfl op
  have x := F1.HasType.var (i := 0) (g := [operand,operator]) rfl arg
  have readF := F1.HasType.inst f input
  have readX := F1.HasType.inst x kw
  have inside : F1.HasType kinds [operand,operator] (.app (.var 1) (.var 0))
      (.app (.var 1) (.app (.var 2) (.var 0))) := .app readF readX
  exact .gen (.gen (.gen (.gen (.lam op (.lam arg inside)))))

/-- The unrestricted source type itself is a lookup from the fixed declaration. -/
theorem original_lookup (kD : HasKind outer D κ) (kV : HasKind outer V κ)
    (kR : HasKind outer R κ) (kA : HasKind outer A .star) :
    HasType [] [declaration] (.var 0) (quantify outer (body D V R A)) := by
  have kp := F1.Embedding.hasKind_embed (F1.Boundary.typing_is_proper supplier)
  apply close_over kp
  have values : Arguments outer kinds [A,R,V,D] := .cons kA (.cons kR (.cons kV (.cons kD .nil)))
  exact values.apply (b := template) (.var (i := 0) (g := [declaration]) rfl
    (ProducersSyntax.omega_closed kp))

/-- The same fixed declaration works for every original higher-order
instance and every exact first-order caller in any first-order context. -/
theorem uniform (kD : HasKind outer D κ) (kV : HasKind outer V κ)
    (kR : HasKind outer R κ) (kA : HasKind outer A .star)
    (ka : HasKind [] a .star) (shape : Conv (quantify outer (body D V R A)) a) :
    HasType [] [] (F1.Q010.numeral 1) a ∧
      ∀ {d t}, F1.FirstContext d → F1.HasKind d t .star →
        HasType d [a] (.var 0) t → F1.HasType d [declaration] (.var 0) t :=
  ApplicationDependency.of_lookup supplier (.conv (original_lookup kD kV kR kA) shape ka)


private abbrev U := Rigid.unitTy
private abbrev sq (t : Ty) := Ty.arr t t
private abbrev squareC := Ty.abs .star (sq (.var 0))
private abbrev idC := Ty.abs .star (.var 0)
private abbrev highV := Ty.abs .star (.arr (.app (.var 1) idC) (.var 0))
private abbrev highSource := Ty.all Rigid.high (body squareC highV squareC U)
private abbrev readAt (t : Ty) := Ty.abs κ (.app (.var 0) t)
private abbrev fType := Ty.all .star (sq (sq (.var 0)))
private abbrev xType (t : Ty) := Ty.all .star (sq (.arr (t.rename Nat.succ) (.var 0)))
private abbrev target (t : Ty) := Ty.arr fType (.arr (xType t) (sq (.arr t U)))

private theorem kU : F1.HasKind d U .star := .all (.arr (.var rfl) (.var rfl))

private theorem opValue : F1.HasType [] [] Term.identity fType := by
  have k : F1.HasKind [.star] (sq (.var 0)) .star := .arr (.var rfl) (.var rfl)
  exact .gen (.lam k (.var rfl k))

private theorem xValue (kt : F1.HasKind [] t .star) : F1.HasType [] [] Term.identity (xType t) := by
  have lifted : F1.HasKind [.star] (t.rename Nat.succ) .star :=
    F1.Boundary.kind_rename kt (fun h => by simp at h)
  have k := F1.HasKind.arr lifted (F1.HasKind.var (i := 0) (k := .star) rfl)
  exact .gen (.lam k (.var rfl k))

private theorem targetKind (kt : F1.HasKind [] t .star) : F1.HasKind [] (target t) .star := by
  have k := F1.HasKind.arr kt kU
  exact .arr (F1.Boundary.typing_is_proper opValue) (.arr (F1.Boundary.typing_is_proper (xValue kt)) (.arr k k))

/-- D(Y)=R(Y)=Y→Y, V(X)=H (λZ.Z) → X and A=U. Both local variables
are used. Both operators and operands have a closed identity inhabitant.
Two distinct exact requests come from one order-two source and from the
same fixed F₁ declaration. -/
theorem higher_order_calls :
    HasType [] [] (F1.Q010.numeral 1) highSource ∧
    HasType [] [highSource] (.var 0) (target U) ∧
    HasType [] [highSource] (.var 0) (target (sq U)) ∧
    F1.HasType [] [declaration] (.var 0) (target U) ∧
    F1.HasType [] [declaration] (.var 0) (target (sq U)) ∧
    F1.HasType [] [] Term.identity fType ∧
    F1.HasType [] [] Term.identity (xType U) ∧ F1.HasType [] [] Term.identity (xType (sq U)) ∧
    (¬ HasType [] [target U] (.var 0) (target (sq U))) ∧
    (¬ HasType [] [target (sq U)] (.var 0) (target U)) := by
  have kS : HasKind [Rigid.high] squareC κ := .abs (.arr (.var rfl) (.var rfl))
  have kV : HasKind [Rigid.high] highV κ := .abs (.arr (.app (.var rfl) (.abs (.var rfl))) (.var rfl))
  have link : HasType [] [declaration] (.var 0) highSource :=
    original_lookup kS kV kS (F1.Embedding.hasKind_embed kU)
  have all := ApplicationDependency.of_lookup supplier link
  have v := HasType.var (d := []) (g := [highSource]) (i := 0) rfl (LocalKinding.proper all.1)
  have read {t : Ty} (kt : F1.HasKind [] t .star) : HasKind [] (readAt t) Rigid.high :=
    .abs (.app (.var rfl) (F1.Embedding.hasKind_embed (Shared.closed_kind kt)))
  have ku : F1.HasKind [] U .star := kU
  have kv := F1.HasKind.arr ku ku
  have one : HasType [] [highSource] (.var 0) (target U) :=
    .conv (.inst v (read ku)) (passes_conv 6 _) (F1.Embedding.hasKind_embed (targetKind ku))
  have two : HasType [] [highSource] (.var 0) (target (sq U)) :=
    .conv (.inst v (read kv)) (passes_conv 6 _) (F1.Embedding.hasKind_embed (targetKind kv))
  have different : ¬ Conv (target U) (target (sq U)) := fun eq =>
    (by decide : target U ≠ target (sq U)) (ObserverPairs.same_normal
      ((isNormal_iff _).1 (by decide)) ((isNormal_iff _).1 (by decide)) eq)
  exact ⟨all.1,one,two,all.2 trivial (targetKind ku) one,all.2 trivial (targetKind kv) two,
    opValue,xValue ku,xValue kv,fun l => different (SharedLookupExamples.arrow_lookup l),
    fun l => different (SharedLookupExamples.arrow_lookup l).sym⟩

end FrontierResearch.Lowering.ApplicationFactorization
