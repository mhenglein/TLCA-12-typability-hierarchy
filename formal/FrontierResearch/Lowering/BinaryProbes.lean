import FrontierResearch.Lowering.ConstructorSource
import FrontierResearch.Lowering.ApplicationResultRead
import FrontierResearch.Lowering.ConstantConstructorJoin

/-! Exact source inversion for the first genuinely binary version of the
independent-operand application.  The term is still lambda f. lambda x. f x;
only the type functions supplied to f and x now take two proper arguments. -/
namespace FrontierResearch.Lowering.BinaryProbes

open Problem5 Problem5.Omega FiniteClients OpenObservations DomainHeads

abbrev Pair := Ty × Ty
abbrev binary : Kind := .arr .star (.arr .star .star)

def eval (g : Ty) (v : Pair) : Ty := .app (.app g v.1) v.2

private def liftPair (v : Pair) : Pair :=
  (v.1.rename Nat.succ, v.2.rename Nat.succ)

private def binaryApp (v : Pair) : Ty :=
  eval (.var 0) (liftPair v)

private theorem binaryApp_sub (v : Pair) (s : Nat → Ty) :
    (binaryApp v).subst (liftSub s) =
      binaryApp (v.1.subst s, v.2.subst s) := by
  change Ty.app (Ty.app (.var 0)
      ((v.1.rename Nat.succ).subst (liftSub s)))
    ((v.2.rename Nat.succ).subst (liftSub s)) = _
  rw [ConversionCore.tySR, ConversionCore.tySR]
  change Ty.app (Ty.app (.var 0)
      ((v.1.subst (fun i => (s i).rename Nat.succ))))
    ((v.2.subst (fun i => (s i).rename Nat.succ))) = _
  rw [← ConversionCore.tyRS, ← ConversionCore.tyRS]
  rfl

private def operator (a b p q : Pair) : Ty :=
  .all binary (.arr (.arr (binaryApp a) (binaryApp b))
    (.arr (binaryApp p) (binaryApp q)))

private def operand (c d : Pair) : Ty :=
  .all binary (.arr (binaryApp c) (binaryApp d))

def source (a b c d p q : Pair) (x z : Ty) : Ty :=
  .arr (operator a b p q) (.arr (operand c d) (.arr x z))

def Matches (ctx : List Kind) (a b c d p q : Pair) (x z : Ty) : Prop :=
  ∃ g y, HasKind ctx g binary ∧ HasKind ctx y binary ∧
    Conv (eval g a) (eval y c) ∧ Conv (eval g b) (eval y d) ∧
    Conv (eval g p) x ∧ Conv (eval g q) z

/-- Substituting an ambient type context acts pointwise on every pair and on
the two result endpoints. -/
theorem source_subst (s : Nat → Ty) :
    (source a b c d p q x z).subst s =
      source (a.1.subst s, a.2.subst s)
        (b.1.subst s, b.2.subst s)
        (c.1.subst s, c.2.subst s)
        (d.1.subst s, d.2.subst s)
        (p.1.subst s, p.2.subst s)
        (q.1.subst s, q.2.subst s)
        (x.subst s) (z.subst s) := by
  unfold source operator operand
  simp only [Ty.subst, binaryApp_sub]

private theorem fill_body (k : Ty) (v : Pair) :
    (binaryApp v).subst (prefixSub [k]) = eval k v := by
  have sub : prefixSub [k] = oneSub k := by
    funext i
    cases i <;> rfl
  rw [sub]
  change Ty.app
    (Ty.app k ((v.1.rename Nat.succ).subst (oneSub k)))
      ((v.2.rename Nat.succ).subst (oneSub k)) = _
  rw [StateTransition.drop_rename, StateTransition.drop_rename]
  rfl

private theorem instantiate_body (k : Ty) (v : Pair) :
    instantiate (binaryApp v) k = eval k v := by
  change Ty.app
    (Ty.app k ((v.1.rename Nat.succ).subst (oneSub k)))
      ((v.2.rename Nat.succ).subst (oneSub k)) = _
  rw [StateTransition.drop_rename, StateTransition.drop_rename]
  rfl

private theorem instantiate_operator (g : Ty) (a b p q : Pair) :
    instantiate (.arr (.arr (binaryApp a) (binaryApp b))
      (.arr (binaryApp p) (binaryApp q))) g =
      .arr (.arr (eval g a) (eval g b))
        (.arr (eval g p) (eval g q)) := by
  change Ty.arr
    (Ty.arr (instantiate (binaryApp a) g) (instantiate (binaryApp b) g))
    (Ty.arr (instantiate (binaryApp p) g) (instantiate (binaryApp q) g)) = _
  rw [instantiate_body, instantiate_body, instantiate_body, instantiate_body]

private theorem eval_kind (hg : HasKind ctx g binary)
    (ha : HasKind ctx v.1 .star) (hb : HasKind ctx v.2 .star) :
    HasKind ctx (eval g v) .star := by
  exact .app (.app hg ha) hb

private theorem eval_first_kind (hg : F1.HasKind ctx g binary)
    (ha : F1.HasKind ctx v.1 .star) (hb : F1.HasKind ctx v.2 .star) :
    F1.HasKind ctx (eval g v) .star := by
  exact .app (.app hg ha) hb

private theorem binary_app_congr (ha : Conv a a') (hb : Conv b b') :
    Conv (binaryApp (a, b)) (binaryApp (a', b')) := by
  exact .app (.app .refl (ConversionNormal.convRename ha Nat.succ))
    (ConversionNormal.convRename hb Nat.succ)

theorem source_congr
    (aa : Conv a.1 a'.1) (ab : Conv a.2 a'.2)
    (bb : Conv b.1 b'.1) (bc : Conv b.2 b'.2)
    (cc : Conv c.1 c'.1) (cd : Conv c.2 c'.2)
    (dd : Conv d.1 d'.1) (de : Conv d.2 d'.2)
    (pp : Conv p.1 p'.1) (pq : Conv p.2 p'.2)
    (qq : Conv q.1 q'.1) (qr : Conv q.2 q'.2)
    (xx : Conv x x') (zz : Conv z z') :
    Conv (source a b c d p q x z) (source a' b' c' d' p' q' x' z') := by
  exact .arr
    (.all (.arr
      (.arr (binary_app_congr aa ab) (binary_app_congr bb bc))
      (.arr (binary_app_congr pp pq) (binary_app_congr qq qr))))
    (.arr (.all (.arr (binary_app_congr cc cd) (binary_app_congr dd de)))
      (.arr xx zz))

private theorem operand_instances
    (src : HasType d [] (F1.Q010.numeral 1)
      (.arr (operator a b p q)
        (.arr (quantify ys (.arr v w)) (.arr x z)))) :
    ∃ g vs, HasKind d g binary ∧ Arguments d ys vs ∧
      Conv (eval g a) (v.subst (prefixSub vs)) ∧
      Conv (eval g b) (w.subst (prefixSub vs)) ∧
      Conv (eval g p) x ∧ Conv (eval g q) z := by
  have allk := LocalKinding.proper src
  have kf := LocalTrace.left allk
  have rest := LocalTrace.right allk
  have karg := LocalTrace.left rest
  have top := IdentityLookup.body_at_arrow src (by simp) kf rest
  have inner := IdentityLookup.body_at_arrow top (by simpa using kf) karg
    (LocalTrace.right rest)
  obtain ⟨_, _, fn, operandUse, read⟩ := ApplicationResultRead.at_arrow.mp inner
  obtain ⟨ks, args, dom, cod⟩ := ConstructorSource.read_operator
    (ks := [binary])
    (dom := .arr (binaryApp a) (binaryApp b))
    (cod := .arr (binaryApp p) (binaryApp q)) (by rfl) fn
  cases args with
  | cons kk tail =>
    cases tail
    rename_i g
    have h := DomainHeads.Arguments.apply
      (b := .arr (.arr (binaryApp a) (binaryApp b))
        (.arr (binaryApp p) (binaryApp q)))
      (ks := [binary]) (.cons kk .nil)
      (HasType.var (i := 0) (g := [operator a b p q]) rfl kf)
    have kd := LocalTrace.left (LocalKinding.proper h)
    have kr := LocalTrace.right (LocalKinding.proper h)
    change HasKind d
      ((Ty.arr (binaryApp a) (binaryApp b)).subst (prefixSub [g])) .star at kd
    change HasKind d
      ((Ty.arr (binaryApp p) (binaryApp q)).subst (prefixSub [g])) .star at kr
    change Conv
      (.arr ((binaryApp a).subst (prefixSub [g]))
        ((binaryApp b).subst (prefixSub [g]))) _ at dom
    change Conv
      (.arr ((binaryApp p).subst (prefixSub [g]))
        ((binaryApp q).subst (prefixSub [g]))) _ at cod
    change HasKind d
      (.arr ((binaryApp a).subst (prefixSub [g]))
        ((binaryApp b).subst (prefixSub [g]))) .star at kd
    change HasKind d
      (.arr ((binaryApp p).subst (prefixSub [g]))
        ((binaryApp q).subst (prefixSub [g]))) .star at kr
    rw [fill_body, fill_body] at dom
    rw [fill_body, fill_body] at cod
    rw [fill_body, fill_body] at kd
    rw [fill_body, fill_body] at kr
    have argument := HasType.conv operandUse dom.sym kd
    obtain ⟨vs, av, left, right⟩ := ConstructorSource.read_operator
      (ks := ys) (dom := v) (cod := w) (by rfl) argument
    have core := HasType.conv
      (HasType.var (i := 0) (g := [.arr (eval g p) (eval g q)]) rfl kr)
      cod (LocalTrace.right (LocalKinding.proper fn))
    have result := SharedLookup.applyUse
      (LookupNormalForm.of_hasType read rfl rfl) core
    obtain ⟨outL, outR⟩ := RigidAtoms.conv_arr_parts
      (SharedLookupExamples.arrow_lookup result)
    exact ⟨g, vs, kk, av, left.sym, right.sym, outL, outR⟩

theorem observations
    (src : HasType d [] (F1.Q010.numeral 1)
      (source a b c d' p q x z)) :
    Matches d a b c d' p q x z := by
  obtain ⟨g, vs, kg, kv, ac, bd, px, qz⟩ := operand_instances
    (a := a) (b := b) (p := p) (q := q) (ys := [binary])
    (v := binaryApp c) (w := binaryApp d') (x := x) (z := z)
    (d := d) (by simpa [source, operand, quantify] using src)
  cases kv with
  | cons ky rest =>
    cases rest
    rename_i y
    exact ⟨g,y,kg,ky,
      ac.trans (fill_body y c ▸ Conv.refl),
      bd.trans (fill_body y d' ▸ Conv.refl), px,qz⟩

/-- A binary application under the binary binder can only be well-kinded when
both of its proper arguments were already well-kinded in the outer context. -/
theorem test_kind (h : HasKind (binary :: d) (binaryApp v) .star) :
    HasKind d v.1 .star ∧ HasKind d v.2 .star := by
  cases h with
  | app fn second =>
    cases fn with
    | app fn first =>
      cases fn with
      | var atZero =>
        cases atZero
        have ident : HasKind d (.abs .star (.abs .star (.var 0))) binary :=
          .abs (.abs (.var rfl))
        have rawFirst := LocalKinding.kind_subst first
          (LocalSubstitution.single_valid ident)
        have rawSecond := LocalKinding.kind_subst second
          (LocalSubstitution.single_valid ident)
        constructor
        · simpa [liftPair, StateTransition.drop_rename] using rawFirst
        · simpa [liftPair, StateTransition.drop_rename] using rawSecond

/-- The kind premises needed by the constructive direction are forced by the
source kind itself. -/
theorem kinds (ks : HasKind ctx (source a b c d p q x z) .star) :
    HasKind ctx a.1 .star ∧ HasKind ctx a.2 .star ∧
    HasKind ctx b.1 .star ∧ HasKind ctx b.2 .star ∧
    HasKind ctx c.1 .star ∧ HasKind ctx c.2 .star ∧
    HasKind ctx d.1 .star ∧ HasKind ctx d.2 .star ∧
    HasKind ctx p.1 .star ∧ HasKind ctx p.2 .star ∧
    HasKind ctx q.1 .star ∧ HasKind ctx q.2 .star ∧
    HasKind ctx x .star ∧ HasKind ctx z .star := by
  have kf := LocalTrace.unAll (LocalTrace.left ks)
  have kin := LocalTrace.left kf
  have kout := LocalTrace.right kf
  have rest := LocalTrace.right ks
  have ky := LocalTrace.unAll (LocalTrace.left rest)
  have kr := LocalTrace.right rest
  obtain ⟨a1,a2⟩ := test_kind (LocalTrace.left kin)
  obtain ⟨b1,b2⟩ := test_kind (LocalTrace.right kin)
  obtain ⟨c1,c2⟩ := test_kind (LocalTrace.left ky)
  obtain ⟨d1,d2⟩ := test_kind (LocalTrace.right ky)
  obtain ⟨p1,p2⟩ := test_kind (LocalTrace.left kout)
  obtain ⟨q1,q2⟩ := test_kind (LocalTrace.right kout)
  exact ⟨a1,a2,b1,b2,c1,c2,d1,d2,p1,p2,q1,q2,
    LocalTrace.left kr, LocalTrace.right kr⟩

theorem source_kind
    (ha : HasKind ctx a.1 .star) (hb : HasKind ctx a.2 .star)
    (hc : HasKind ctx b.1 .star) (hd : HasKind ctx b.2 .star)
    (he : HasKind ctx c.1 .star) (hf : HasKind ctx c.2 .star)
    (hi : HasKind ctx d.1 .star) (hj : HasKind ctx d.2 .star)
    (hp : HasKind ctx p.1 .star) (hq : HasKind ctx p.2 .star)
    (hr : HasKind ctx q.1 .star) (hs : HasKind ctx q.2 .star)
    (hx : HasKind ctx x .star) (hz : HasKind ctx z .star) :
    HasKind ctx (source a b c d p q x z) .star := by
  have fk : HasKind (binary :: ctx) (.var 0) binary := .var rfl
  have appK {u : Pair} (hu : HasKind ctx u.1 .star)
      (hv : HasKind ctx u.2 .star) :
      HasKind (binary :: ctx) (binaryApp u) .star := by
    exact .app (.app fk (ProducersSyntax.omega_rename hu (fun h => by simpa using h)))
      (ProducersSyntax.omega_rename hv (fun h => by simpa using h))
  exact .arr
    (.all (.arr (.arr (appK ha hb) (appK hc hd))
      (.arr (appK hp hq) (appK hr hs))))
    (.arr (.all (.arr (appK he hf) (appK hi hj))) (.arr hx hz))

theorem source_first_kind
    (ha : F1.HasKind ctx a.1 .star) (hb : F1.HasKind ctx a.2 .star)
    (hc : F1.HasKind ctx b.1 .star) (hd : F1.HasKind ctx b.2 .star)
    (he : F1.HasKind ctx c.1 .star) (hf : F1.HasKind ctx c.2 .star)
    (hi : F1.HasKind ctx d.1 .star) (hj : F1.HasKind ctx d.2 .star)
    (hp : F1.HasKind ctx p.1 .star) (hq : F1.HasKind ctx p.2 .star)
    (hr : F1.HasKind ctx q.1 .star) (hs : F1.HasKind ctx q.2 .star)
    (hx : F1.HasKind ctx x .star) (hz : F1.HasKind ctx z .star) :
    F1.HasKind ctx (source a b c d p q x z) .star := by
  have fk : F1.HasKind (binary :: ctx) (.var 0) binary := .var rfl
  have appK {u : Pair} (hu : F1.HasKind ctx u.1 .star)
      (hv : F1.HasKind ctx u.2 .star) :
      F1.HasKind (binary :: ctx) (binaryApp u) .star := by
    exact .app (.app fk (F1.Boundary.kind_rename hu (fun h => by simpa using h)))
      (F1.Boundary.kind_rename hv (fun h => by simpa using h))
  exact .arr
    (.all (.arr (.arr (appK ha hb) (appK hc hd))
      (.arr (appK hp hq) (appK hr hs))))
    (.arr (.all (.arr (appK he hf) (appK hi hj))) (.arr hx hz))

/-- First-order construction from the two binary constructors and the four
displayed conversions. -/
theorem build_first
    (ha : F1.HasKind ctx a.1 .star) (hb : F1.HasKind ctx a.2 .star)
    (hc : F1.HasKind ctx b.1 .star) (hd : F1.HasKind ctx b.2 .star)
    (he : F1.HasKind ctx c.1 .star) (hf : F1.HasKind ctx c.2 .star)
    (hi : F1.HasKind ctx d.1 .star) (hj : F1.HasKind ctx d.2 .star)
    (hp : F1.HasKind ctx p.1 .star) (hq : F1.HasKind ctx p.2 .star)
    (hr : F1.HasKind ctx q.1 .star) (hs : F1.HasKind ctx q.2 .star)
    (hx : F1.HasKind ctx x .star) (hz : F1.HasKind ctx z .star)
    (kg : F1.HasKind ctx g binary) (ky : F1.HasKind ctx y binary)
    (ac : Conv (eval g a) (eval y c))
    (bd : Conv (eval g b) (eval y d))
    (px : Conv (eval g p) x) (qz : Conv (eval g q) z) :
    F1.HasType ctx [] (F1.Q010.numeral 1) (source a b c d p q x z) := by
  have fk : F1.HasKind (binary :: ctx) (.var 0) binary := .var rfl
  have appK {u : Pair} (hu : F1.HasKind ctx u.1 .star)
      (hv : F1.HasKind ctx u.2 .star) :
      F1.HasKind (binary :: ctx) (binaryApp u) .star := by
    exact .app (.app fk (F1.Boundary.kind_rename hu (fun h => by simpa using h)))
      (F1.Boundary.kind_rename hv (fun h => by simpa using h))
  have kf : F1.HasKind ctx (operator a b p q) .star :=
    .all (.arr (.arr (appK ha hb) (appK hc hd))
      (.arr (appK hp hq) (appK hr hs)))
  have karg : F1.HasKind ctx (operand c d) .star :=
    .all (.arr (appK he hf) (appK hi hj))
  apply F1.HasType.lam kf
  apply F1.HasType.lam karg
  have fn := F1.HasType.inst
    (F1.HasType.var (i := 1) (g := [operand c d,operator a b p q]) rfl kf) kg
  have operandUse := F1.HasType.inst
    (F1.HasType.var (i := 0) (g := [operand c d,operator a b p q]) rfl karg) ky
  rw [instantiate_operator] at fn
  change F1.HasType ctx [operand c d,operator a b p q] _
    (.arr (instantiate (binaryApp c) y) (instantiate (binaryApp d) y)) at operandUse
  rw [instantiate_body, instantiate_body] at operandUse
  have input := F1.HasKind.arr
    (eval_first_kind (g := g) (v := a) kg ha hb)
    (eval_first_kind (g := g) (v := b) kg hc hd)
  have meet := F1.HasType.conv operandUse
    (ConversionReflection.reflect_conv (F1.Boundary.typing_is_proper operandUse)
      input (.arr ac.sym bd.sym)) input
  have app := F1.HasType.app fn meet
  exact .conv app
    (ConversionReflection.reflect_conv (F1.Boundary.typing_is_proper app)
      (.arr hx hz) (.arr px qz)) (.arr hx hz)

theorem source_iff
    (ks : HasKind ctx (source a b c d p q x z) .star) :
    HasType ctx [] (F1.Q010.numeral 1) (source a b c d p q x z) ↔
      Matches ctx a b c d p q x z := by
  refine ⟨observations, ?_⟩
  rintro ⟨g,y,kg,ky,ac,bd,px,qz⟩
  have kf := LocalTrace.left ks
  have rest := LocalTrace.right ks
  have karg := LocalTrace.left rest
  obtain ⟨ka1,ka2,kb1,kb2,kc1,kc2,kd1,kd2,kp1,kp2,kq1,kq2,kx,kz⟩ := kinds ks
  apply HasType.lam kf
  apply HasType.lam karg
  have fn := HasType.inst
    (HasType.var (i := 1) (g := [operand c d,operator a b p q]) rfl kf) kg
  have operandUse := HasType.inst
    (HasType.var (i := 0) (g := [operand c d,operator a b p q]) rfl karg) ky
  rw [instantiate_operator] at fn
  change HasType ctx [operand c d,operator a b p q] _
    (.arr (instantiate (binaryApp c) y) (instantiate (binaryApp d) y)) at operandUse
  rw [instantiate_body, instantiate_body] at operandUse
  have input : HasKind ctx (.arr (eval g a) (eval g b)) .star :=
    .arr (eval_kind kg ka1 ka2) (eval_kind kg kb1 kb2)
  have meet := HasType.conv operandUse (.arr ac.sym bd.sym) input
  exact .conv (.app fn meet) (.arr px qz) (LocalTrace.right rest)

end FrontierResearch.Lowering.BinaryProbes
