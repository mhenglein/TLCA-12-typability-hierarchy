import FrontierResearch.Lowering.ConstantConstructorJoin

namespace FrontierResearch.Lowering.RepeatedOperandSupplier

open Problem5 Problem5.Omega FiniteClients OpenObservations DomainHeads
open ConstantConstructorJoin

private theorem pair_at (a b k : Ty) :
    Conv (instantiate (pair a b) k) (.arr (.app k a) (.app k b)) := by
  change Conv
    (.arr (.app k ((a.rename Nat.succ).subst (oneSub k)))
      (.app k ((b.rename Nat.succ).subst (oneSub k))))
    (.arr (.app k a) (.app k b))
  rw [StateTransition.drop_rename, StateTransition.drop_rename]
  exact .refl

private theorem op_at (a b p q k : Ty) :
    Conv (instantiate (.arr (pair a b) (pair p q)) k)
      (.arr (.arr (.app k a) (.app k b)) (.arr (.app k p) (.app k q))) := by
  change Conv
    (.arr (instantiate (pair a b) k) (instantiate (pair p q) k))
    (.arr (.arr (.app k a) (.app k b)) (.arr (.app k p) (.app k q)))
  exact .arr (pair_at a b k) (pair_at p q k)

private abbrev constant (t : Ty) := Ty.abs .star (t.rename Nat.succ)

private theorem at_test (t x : Ty) : Conv (.app (constant t) x) t := by
  have h : Conv (.app (constant t) x) (instantiate (t.rename Nat.succ) x) := .beta
  change Conv _ ((t.rename Nat.succ).subst (oneSub x)) at h
  rwa [StateTransition.drop_rename] at h

private theorem operand_at (c k a : Ty) :
    Conv (instantiate (pair c c) (constant (.app k a)))
      (.arr (.app k a) (.app k a)) := by
  exact (pair_at c c (constant (.app k a))).trans
    (.arr (at_test (.app k a) c) (at_test (.app k a) c))

/-- The open target used by the repeated-operand construction. -/
def sourceType (a b c p q x z : Ty) :=
  Ty.arr (op a b p q) (.arr (arg c c) (.arr x z))

/-- The body of the fixed declaration, with one shared unary constructor. -/
def body (a c p q k : Ty) :=
  Ty.arr (op a a p q) (.arr (arg c c)
    (.arr (.app k p) (.app k q)))

private theorem pair_kind (ha : F1.HasKind d a .star) (hb : F1.HasKind d b .star) :
    F1.HasKind (Rigid.unary :: d) (pair a b) .star := by
  have g : F1.HasKind (Rigid.unary :: d) (.var 0) Rigid.unary := .var rfl
  exact .arr (.app g (F1.Boundary.kind_rename ha (fun h => by simpa using h)))
    (.app g (F1.Boundary.kind_rename hb (fun h => by simpa using h)))

private theorem op_kind (ha : F1.HasKind d a .star) (hb : F1.HasKind d b .star)
    (hp : F1.HasKind d p .star) (hq : F1.HasKind d q .star) :
    F1.HasKind d (op a b p q) .star :=
  .all (.arr (pair_kind ha hb) (pair_kind hp hq))

private theorem arg_kind (hc : F1.HasKind d c .star) :
    F1.HasKind d (arg c c) .star :=
  .all (pair_kind hc hc)

private theorem body_kind (ha : F1.HasKind d a .star) (hc : F1.HasKind d c .star)
    (hp : F1.HasKind d p .star) (hq : F1.HasKind d q .star)
    (hk : F1.HasKind d k Rigid.unary) : F1.HasKind d (body a c p q k) .star := by
  exact .arr (op_kind ha ha hp hq) (.arr (arg_kind hc)
    (.arr (.app hk hp) (.app hk hq)))

theorem build (ha : F1.HasKind d a .star) (hc : F1.HasKind d c .star)
    (hp : F1.HasKind d p .star) (hq : F1.HasKind d q .star)
    (hk : F1.HasKind d k Rigid.unary) :
    F1.HasType d g (F1.Q010.numeral 1) (body a c p q k) := by
  have ka : F1.HasKind d (.app k a) .star := .app hk ha
  have ky : F1.HasKind d (constant (.app k a)) Rigid.unary :=
    .abs (F1.Boundary.kind_rename ka (fun h => by simpa using h))
  have kop : F1.HasKind d (op a a p q) .star := op_kind ha ha hp hq
  have karg : F1.HasKind d (arg c c) .star := arg_kind hc
  apply F1.HasType.lam kop
  apply F1.HasType.lam karg
  have fn := F1.HasType.inst (F1.HasType.var (d := d)
    (g := arg c c :: op a a p q :: g) (i := 1) rfl kop) hk
  have x := F1.HasType.inst (F1.HasType.var (d := d)
    (g := arg c c :: op a a p q :: g) (i := 0) rfl karg) ky
  let input : Ty := .arr (.app k a) (.app k a)
  let output : Ty := .arr (.app k p) (.app k q)
  have kinput : F1.HasKind d input .star := .arr ka ka
  have koutput : F1.HasKind d output .star := .arr (.app hk hp) (.app hk hq)
  exact .app
    (.conv fn (ConversionReflection.reflect_conv (F1.Boundary.typing_is_proper fn)
      (.arr kinput koutput) (op_at a a p q k)) (.arr kinput koutput))
    (.conv x (ConversionReflection.reflect_conv (F1.Boundary.typing_is_proper x)
      kinput (operand_at c k a)) kinput)

private abbrev params : List Kind := [.star, .star, .star, .star, Rigid.unary]
private abbrev template := body (.var 0) (.var 1) (.var 2) (.var 3) (.var 4)

/-- ∀K Q P C A. (op A A P Q) → (arg C C) → (K P → K Q). -/
def declaration := quantify params template

theorem supplier : F1.HasType [] [] (F1.Q010.numeral 1) declaration := by
  have ha : F1.HasKind params (.var 0) .star := .var rfl
  have hc : F1.HasKind params (.var 1) .star := .var rfl
  have hp : F1.HasKind params (.var 2) .star := .var rfl
  have hq : F1.HasKind params (.var 3) .star := .var rfl
  have hk : F1.HasKind params (.var 4) Rigid.unary := .var rfl
  iterate 5 apply F1.HasType.gen
  exact build ha hc hp hq hk

private theorem pair_kind_omega (ha : HasKind d a .star) (hb : HasKind d b .star) :
    HasKind (Rigid.unary :: d) (pair a b) .star := by
  have shift {z} (h : HasKind d z .star) :
      HasKind (Rigid.unary :: d) (z.rename Nat.succ) .star :=
    ProducersSyntax.omega_rename h (fun look => by simpa using look)
  have g : HasKind (Rigid.unary :: d) (.var 0) Rigid.unary := .var rfl
  exact .arr (.app g (shift ha)) (.app g (shift hb))

private theorem op_kind_omega (ha : HasKind d a .star) (hb : HasKind d b .star)
    (hp : HasKind d p .star) (hq : HasKind d q .star) :
    HasKind d (op a b p q) .star :=
  .all (.arr (pair_kind_omega ha hb) (pair_kind_omega hp hq))

private theorem arg_kind_omega (hc : HasKind d c .star) :
    HasKind d (arg c c) .star :=
  .all (pair_kind_omega hc hc)

private theorem target_kind (ha : HasKind d a .star) (hb : HasKind d b .star)
    (hc : HasKind d c .star) (hp : HasKind d p .star) (hq : HasKind d q .star)
    (hx : HasKind d x .star) (hz : HasKind d z .star) :
    HasKind d (sourceType a b c p q x z) .star :=
  .arr (op_kind_omega ha hb hp hq) (.arr (arg_kind_omega hc) (.arr hx hz))

private theorem pair_conv (hab : Conv a b) (hcd : Conv c d) :
    Conv (pair a c) (pair b d) := by
  unfold pair
  exact .arr (.app .refl (ConversionNormal.convRename hab Nat.succ))
    (.app .refl (ConversionNormal.convRename hcd Nat.succ))

private theorem op_conv (hab : Conv a b) :
    Conv (op a a p q) (op a b p q) := by
  unfold op
  exact .all (.arr (pair_conv .refl hab) .refl)

private theorem body_conv (hab : Conv a b) (hx : Conv (.app k p) x)
    (hz : Conv (.app k q) z) :
    Conv (body a c p q k) (sourceType a b c p q x z) := by
  exact .arr (op_conv hab) (.arr .refl (.arr hx hz))

/-- Read the fixed declaration back at the source's shared constructor. -/
theorem original_lookup (ha : HasKind outer a .star) (hb : HasKind outer b .star)
    (hc : HasKind outer c .star) (hp : HasKind outer p .star)
    (hq : HasKind outer q .star) (hx : HasKind outer x .star)
    (hz : HasKind outer z .star) (hk : HasKind outer k Rigid.unary)
    (hab : Conv a b) (left : Conv (.app k p) x) (right : Conv (.app k q) z) :
    HasType [] [declaration] (.var 0)
      (quantify outer (sourceType a b c p q x z)) := by
  have kp := F1.Embedding.hasKind_embed (F1.Boundary.typing_is_proper supplier)
  apply close_over kp
  have args : Arguments outer params [a, c, p, q, k] :=
    .cons ha (.cons hc (.cons hp (.cons hq (.cons hk .nil))))
  have raw := args.apply (b := template)
    (.var (i := 0) (g := [declaration]) rfl (ProducersSyntax.omega_closed kp))
  exact .conv raw (body_conv hab left right)
    (target_kind ha hb hc hp hq hx hz)

/-- The repeated operand has one fixed first-order declaration for every
proper caller satisfying the shared-constructor equations. -/
theorem uniform (ha : HasKind outer a .star) (hb : HasKind outer b .star)
    (hc : HasKind outer c .star) (hp : HasKind outer p .star)
    (hq : HasKind outer q .star) (hx : HasKind outer x .star)
    (hz : HasKind outer z .star) (hk : HasKind outer k Rigid.unary)
    (hab : Conv a b) (left : Conv (.app k p) x) (right : Conv (.app k q) z) :
    HasType [] [] (F1.Q010.numeral 1)
        (quantify outer (sourceType a b c p q x z)) ∧
      ∀ {d t}, F1.FirstContext d → F1.HasKind d t .star →
        HasType d [quantify outer (sourceType a b c p q x z)] (.var 0) t →
        F1.HasType d [declaration] (.var 0) t :=
  ApplicationDependency.of_lookup supplier
    (original_lookup ha hb hc hp hq hx hz hk hab left right)

/-- The fixed declaration for the constant-constructor branch remains exposed
alongside the repeated-operand declaration. -/
abbrev constantDeclaration := ConstantConstructorJoin.declaration

theorem constantSupplier :
    F1.HasType [] [] (F1.Q010.numeral 1) constantDeclaration :=
  ConstantConstructorJoin.supplier

private abbrev constantParams : List Kind :=
  [.star, .star, .star, .star, .star, .star, .star]

private theorem constant_lookup (ha : HasKind outer a .star) (hb : HasKind outer b .star)
    (hc : HasKind outer c .star) (hp : HasKind outer p .star)
    (hq : HasKind outer q .star) (hx : HasKind outer x .star) :
    HasType [] [constantDeclaration] (.var 0)
      (quantify outer (ConstantConstructorJoin.body a b c c p q x)) := by
  have kp := F1.Embedding.hasKind_embed
    (F1.Boundary.typing_is_proper ConstantConstructorJoin.supplier)
  apply close_over kp
  have args : Arguments outer constantParams [a, b, c, c, p, q, x] :=
    .cons ha (.cons hb (.cons hc (.cons hc (.cons hp (.cons hq (.cons hx .nil))))))
  exact args.apply
    (b := ConstantConstructorJoin.body (.var 0) (.var 1) (.var 2) (.var 3)
      (.var 4) (.var 5) (.var 6))
    (.var (i := 0) (g := [constantDeclaration]) rfl (ProducersSyntax.omega_closed kp))

/-- If the two result endpoints agree, the constant-constructor supplier also
serves every caller of the displayed target. -/
theorem constant_uniform (ha : HasKind outer a .star) (hb : HasKind outer b .star)
    (hc : HasKind outer c .star) (hp : HasKind outer p .star)
    (hq : HasKind outer q .star) (hx : HasKind outer x .star)
    (hz : HasKind outer z .star) (equal : Conv x z) :
    HasType [] [] (F1.Q010.numeral 1)
        (quantify outer (sourceType a b c p q x z)) ∧
      ∀ {d t}, F1.FirstContext d → F1.HasKind d t .star →
        HasType d [quantify outer (sourceType a b c p q x z)] (.var 0) t →
        F1.HasType d [constantDeclaration] (.var 0) t := by
  have eqBody : Conv (ConstantConstructorJoin.body a b c c p q x)
      (sourceType a b c p q x z) := by
    exact .arr .refl (.arr .refl (.arr .refl equal))
  have newKind : HasKind []
      (quantify outer (sourceType a b c p q x z)) .star :=
    quantify_kind (target_kind ha hb hc hp hq hx hz)
  exact ApplicationDependency.of_lookup ConstantConstructorJoin.supplier
    (.conv (constant_lookup ha hb hc hp hq hx)
      (quantify_conv outer eqBody) newKind)

end FrontierResearch.Lowering.RepeatedOperandSupplier
