import FrontierResearch.Lowering.RepeatedOperandCriterion

/-! Reading and constructing the typing of E = λf.λx.f x when both
operands quantify their own unary constructor. -/
namespace FrontierResearch.Lowering.IndependentProbes

open Problem5 Problem5.Omega FiniteClients OpenObservations DomainHeads
open ConstantConstructorJoin (op arg pair)

/-- The operator observes its choice at A,B,P,Q. The independently
quantified operand observes its own choice at C,D. -/
def source (a b c d p q x z : Ty) :=
  Ty.arr (op a b p q) (.arr (arg c d) (.arr x z))

/-- Two matching input tests and two specified output tests. -/
def Matches (ctx : List Kind) (a b c d p q x z : Ty) : Prop :=
  ∃ g y, HasKind ctx g Rigid.unary ∧ HasKind ctx y Rigid.unary ∧
    Conv (.app g a) (.app y c) ∧ Conv (.app g b) (.app y d) ∧
    Conv (.app g p) x ∧ Conv (.app g q) z

theorem observations (src : HasType ctx [] (F1.Q010.numeral 1) (source a b c d p q x z)) :
    Matches ctx a b c d p q x z := by
  obtain ⟨g,vs,kg,kv,ac,bd,px,qz⟩ :=
    RepeatedOperand.operand_instances (ys := [Rigid.unary]) (v := .app (.var 0) (c.rename Nat.succ))
      (w := .app (.var 0) (d.rename Nat.succ)) src
  cases kv with
  | cons ky rest =>
    cases rest
    rename_i y
    obtain ⟨e,f⟩ := Ty.arr.inj (RepeatedOperand.fill_pair y c d)
    exact ⟨g,y,kg,ky,ac.trans (e ▸ Conv.refl),bd.trans (f ▸ Conv.refl),px,qz⟩

/-- Composition inside the calculus, with no constructor η rule. -/
def compose (g k : Ty) : Ty :=
  .abs .star (.app (g.rename Nat.succ) (.app (k.rename Nat.succ) (.var 0)))

theorem compose_at (g k a : Ty) : Conv (.app (compose g k) a) (.app g (.app k a)) := by
  apply Conv.trans Conv.beta
  change Conv (.app ((g.rename Nat.succ).subst (oneSub a))
    (.app ((k.rename Nat.succ).subst (oneSub a)) a)) _
  rw [StateTransition.drop_rename, StateTransition.drop_rename]
  exact .refl

theorem compose_kind (hg : HasKind ctx g Rigid.unary) (hk : HasKind ctx k Rigid.unary) :
    HasKind ctx (compose g k) Rigid.unary :=
  .abs (.app (ProducersSyntax.omega_rename hg (fun h => by simpa using h))
    (.app (ProducersSyntax.omega_rename hk (fun h => by simpa using h)) (.var rfl)))

private theorem compose_first (hg : F1.HasKind ctx g Rigid.unary)
    (hk : F1.HasKind ctx k Rigid.unary) : F1.HasKind ctx (compose g k) Rigid.unary :=
  .abs (.app (F1.Boundary.kind_rename hg (fun h => by simpa using h))
    (.app (F1.Boundary.kind_rename hk (fun h => by simpa using h)) (.var rfl)))

private theorem inst_pair (k a b : Ty) :
    instantiate (pair a b) k = .arr (.app k a) (.app k b) := by
  change Ty.arr (.app k ((a.rename Nat.succ).subst (oneSub k)))
    (.app k ((b.rename Nat.succ).subst (oneSub k))) = _
  rw [StateTransition.drop_rename,StateTransition.drop_rename]

private theorem inst_op (g a b p q : Ty) :
    instantiate (.arr (pair a b) (pair p q)) g =
      .arr (.arr (.app g a) (.app g b)) (.arr (.app g p) (.app g q)) := by
  change Ty.arr (instantiate (pair a b) g) (instantiate (pair p q) g) = _
  rw [inst_pair,inst_pair]

theorem kinds (ks : HasKind ctx (source a b c d p q x z) .star) :
    HasKind ctx a .star ∧ HasKind ctx b .star ∧ HasKind ctx c .star ∧ HasKind ctx d .star ∧
    HasKind ctx p .star ∧ HasKind ctx q .star ∧ HasKind ctx x .star ∧ HasKind ctx z .star := by
  have kf := LocalTrace.unAll (LocalTrace.left ks)
  have ki := LocalTrace.left kf
  have ko := LocalTrace.right kf
  have rest := LocalTrace.right ks
  have ky := LocalTrace.unAll (LocalTrace.left rest)
  have kr := LocalTrace.right rest
  exact ⟨RepeatedOperand.test_kind (LocalTrace.left ki), RepeatedOperand.test_kind (LocalTrace.right ki),
    RepeatedOperand.test_kind (LocalTrace.left ky), RepeatedOperand.test_kind (LocalTrace.right ky),
    RepeatedOperand.test_kind (LocalTrace.left ko), RepeatedOperand.test_kind (LocalTrace.right ko),
    LocalTrace.left kr, LocalTrace.right kr⟩

/-- The equations characterize the exact source typing in its original kind context. -/
theorem source_iff (ks : HasKind ctx (source a b c d p q x z) .star) :
    HasType ctx [] (F1.Q010.numeral 1) (source a b c d p q x z) ↔ Matches ctx a b c d p q x z := by
  refine ⟨observations,?_⟩
  rintro ⟨g,y,kg,ky,ac,bd,px,qz⟩
  have kf := LocalTrace.left ks
  have rest := LocalTrace.right ks
  have karg := LocalTrace.left rest
  obtain ⟨ka,kb,_,_,_,_,_,_⟩ := kinds ks
  apply HasType.lam kf
  apply HasType.lam karg
  have fn := HasType.inst (HasType.var (i := 1) (g := [arg c d,op a b p q]) rfl kf) kg
  have operand := HasType.inst (HasType.var (i := 0) (g := [arg c d,op a b p q]) rfl karg) ky
  rw [inst_op] at fn
  rw [inst_pair] at operand
  exact .conv (.app fn (.conv operand (.arr ac.sym bd.sym) (.arr (.app kg ka) (.app kg kb))))
    (.arr px qz) (LocalTrace.right rest)

/-- A first-order construction with any two first-order choices satisfying
the displayed equations. Conversion is reflected at well-kinded endpoints. -/
private theorem build_first (ha : F1.HasKind ctx a .star) (hb : F1.HasKind ctx b .star)
    (hc : F1.HasKind ctx c .star) (hd : F1.HasKind ctx d .star)
    (hp : F1.HasKind ctx p .star) (hq : F1.HasKind ctx q .star)
    (hx : F1.HasKind ctx x .star) (hz : F1.HasKind ctx z .star)
    (kg : F1.HasKind ctx g Rigid.unary) (ky : F1.HasKind ctx y Rigid.unary)
    (ac : Conv (.app g a) (.app y c)) (bd : Conv (.app g b) (.app y d))
    (px : Conv (.app g p) x) (qz : Conv (.app g q) z) :
    F1.HasType ctx [] (F1.Q010.numeral 1) (source a b c d p q x z) := by
  have kf : F1.HasKind ctx (op a b p q) .star :=
    .all (.arr (ConstantConstructorJoin.pair_kind ha hb) (ConstantConstructorJoin.pair_kind hp hq))
  have karg : F1.HasKind ctx (arg c d) .star := .all (ConstantConstructorJoin.pair_kind hc hd)
  apply F1.HasType.lam kf
  apply F1.HasType.lam karg
  have fn := F1.HasType.inst (F1.HasType.var (i := 1) (g := [arg c d,op a b p q]) rfl kf) kg
  have operand := F1.HasType.inst (F1.HasType.var (i := 0) (g := [arg c d,op a b p q]) rfl karg) ky
  rw [inst_op] at fn
  rw [inst_pair] at operand
  have input := F1.HasKind.arr (.app kg ha) (.app kg hb)
  have meet := F1.HasType.conv operand (ConversionReflection.reflect_conv
    (F1.Boundary.typing_is_proper operand) input (.arr ac.sym bd.sym)) input
  have app := F1.HasType.app fn meet
  exact .conv app (ConversionReflection.reflect_conv (F1.Boundary.typing_is_proper app)
    (.arr hx hz) (.arr px qz)) (.arr hx hz)

/-- Which of the two separately quantified variables receives a composition. -/
inductive Orientation where
  | operatorComposes
  | operandComposes

/-- With the first orientation f uses J∘K and x uses J. With the second,
f uses J and x uses J∘K. Only proper and unary parameters are needed. -/
def aligned (direction : Orientation) (a b p q j k : Ty) :=
  match direction with
  | .operatorComposes => source a b (.app k a) (.app k b) p q
      (.app j (.app k p)) (.app j (.app k q))
  | .operandComposes => source (.app k a) (.app k b) a b p q (.app j p) (.app j q)

private abbrev params : List Kind := [.star,.star,.star,.star,Rigid.unary,Rigid.unary]
private abbrev template (direction : Orientation) :=
  aligned direction (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5)

def declaration (direction : Orientation) := quantify params (template direction)

theorem supplier (direction : Orientation) :
    F1.HasType [] [] (F1.Q010.numeral 1) (declaration direction) := by
  have a : F1.HasKind params (.var 0) .star := .var rfl
  have b : F1.HasKind params (.var 1) .star := .var rfl
  have p : F1.HasKind params (.var 2) .star := .var rfl
  have q : F1.HasKind params (.var 3) .star := .var rfl
  have j : F1.HasKind params (.var 4) Rigid.unary := .var rfl
  have k : F1.HasKind params (.var 5) Rigid.unary := .var rfl
  iterate 6 apply F1.HasType.gen
  cases direction with
  | operatorComposes =>
    exact build_first a b (.app k a) (.app k b) p q (.app j (.app k p)) (.app j (.app k q))
      (compose_first j k) j (compose_at _ _ _) (compose_at _ _ _) (compose_at _ _ _) (compose_at _ _ _)
  | operandComposes =>
    exact build_first (.app k a) (.app k b) a b p q (.app j p) (.app j q) j
      (compose_first j k) (compose_at _ _ _).sym (compose_at _ _ _).sym .refl .refl

/-- Each scheme can be instantiated back in Fω using constructors from the
original kind context, including constructors with higher-order parameters. -/
theorem aligned_lookup (direction : Orientation)
    (ha : HasKind outer a .star) (hb : HasKind outer b .star)
    (hp : HasKind outer p .star) (hq : HasKind outer q .star)
    (hj : HasKind outer j Rigid.unary) (hk : HasKind outer k Rigid.unary) :
    HasType [] [declaration direction] (.var 0)
      (quantify outer (aligned direction a b p q j k)) := by
  have kp := F1.Embedding.hasKind_embed (F1.Boundary.typing_is_proper (supplier direction))
  apply close_over kp
  have args : Arguments outer params [a,b,p,q,j,k] :=
    .cons ha (.cons hb (.cons hp (.cons hq (.cons hj (.cons hk .nil)))))
  cases direction <;> exact args.apply (b := template _)
    (.var (i := 0) (g := [declaration _]) rfl (ProducersSyntax.omega_closed kp))

private theorem pair_congr (ha : Conv a a') (hb : Conv b b') : Conv (pair a b) (pair a' b') :=
  .arr (.app .refl (ConversionNormal.convRename ha Nat.succ)) (.app .refl (ConversionNormal.convRename hb Nat.succ))

theorem source_congr (aa : Conv a a') (bb : Conv b b') (cc : Conv c c') (dd : Conv d d')
    (pp : Conv p p') (qq : Conv q q') (xx : Conv x x') (zz : Conv z z') :
    Conv (source a b c d p q x z) (source a' b' c' d' p' q' x' z') :=
  .arr (.all (.arr (pair_congr aa bb) (pair_congr pp qq))) (.arr (.all (pair_congr cc dd)) (.arr xx zz))

/-- The original source is an instance of the low declaration once its
open body is convertible to that orientation. -/
theorem lookup_of_aligned (direction : Orientation)
    (ha : HasKind outer a .star) (hb : HasKind outer b .star)
    (hp : HasKind outer p .star) (hq : HasKind outer q .star)
    (hj : HasKind outer j Rigid.unary) (hk : HasKind outer k Rigid.unary)
    (ks : HasKind outer s .star) (eq : Conv (aligned direction a b p q j k) s) :
    HasType [] [declaration direction] (.var 0) (quantify outer s) :=
  .conv (aligned_lookup direction ha hb hp hq hj hk) (quantify_conv outer eq) (quantify_kind ks)

/-- Formation in Fω only requires proper probes. The surrounding kinds are unrestricted. -/
theorem source_kind (ha : HasKind ctx a .star) (hb : HasKind ctx b .star)
    (hc : HasKind ctx c .star) (hd : HasKind ctx d .star) (hp : HasKind ctx p .star)
    (hq : HasKind ctx q .star) (hx : HasKind ctx x .star) (hz : HasKind ctx z .star) :
    HasKind ctx (source a b c d p q x z) .star := by
  have fk : HasKind (Rigid.unary :: ctx) (.var 0) Rigid.unary := .var rfl
  have pairK {u v : Ty} (hu : HasKind ctx u .star) (hv : HasKind ctx v .star) :
      HasKind (Rigid.unary :: ctx) (pair u v) .star :=
    .arr (.app fk (ProducersSyntax.omega_rename hu (fun h => by simpa using h)))
      (.app fk (ProducersSyntax.omega_rename hv (fun h => by simpa using h)))
  exact .arr (.all (.arr (pairK ha hb) (pairK hp hq))) (.arr (.all (pairK hc hd)) (.arr hx hz))

theorem source_first_kind (ha : F1.HasKind ctx a .star) (hb : F1.HasKind ctx b .star)
    (hc : F1.HasKind ctx c .star) (hd : F1.HasKind ctx d .star)
    (hp : F1.HasKind ctx p .star) (hq : F1.HasKind ctx q .star)
    (hx : F1.HasKind ctx x .star) (hz : F1.HasKind ctx z .star) :
    F1.HasKind ctx (source a b c d p q x z) .star :=
  .arr (.all (.arr (ConstantConstructorJoin.pair_kind ha hb) (ConstantConstructorJoin.pair_kind hp hq)))
    (.arr (.all (ConstantConstructorJoin.pair_kind hc hd)) (.arr hx hz))

end FrontierResearch.Lowering.IndependentProbes
