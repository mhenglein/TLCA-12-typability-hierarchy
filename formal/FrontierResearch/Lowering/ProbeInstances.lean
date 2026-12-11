import FrontierResearch.Lowering.DomainProbe

/-! A single first-order declaration of N serves all requests with
three successive arrows down the left side. Payloads remain arbitrary
and a caller may close any first-order prefix around the whole type. -/
namespace FrontierResearch.Lowering.ProbeInstances
open Problem5 Problem5.Omega
open CallDichotomy DomainProbe FreeHeadLowering

-- R and S are the two unary parameters of p. In W's body the
-- variable order is c, a, S, R. Write J(a) = a → R a.
private abbrev un := Kind.arr .star .star
private abbrev L (a b c : Ty) := Ty.arr (.arr a b) c
private abbrev A := L (.var 1) (.app (.var 3) (.var 1)) (.var 0)
private abbrev W := Ty.all .star (.all .star (.arr A (.app (.var 2) A)))
private abbrev p := Ty.all un (.all un (.arr W W))

/-- Four ordinary type parameters, chosen independently. -/
def scheme : Ty := .all .star (.all .star (.all .star (.all .star
  (.arr (.arr (.arr (.var 3) (.var 2)) (.var 1)) (.var 0)))))

private theorem kw : F1.HasKind (un :: un :: d) W .star := by
  have a : F1.HasKind (.star :: .star :: un :: un :: d) A .star :=
    .arr (.arr (.var rfl) (.app (.var rfl) (.var rfl))) (.var rfl)
  exact .all (.all (.arr a (.app (.var rfl) a)))

private theorem kp : F1.HasKind d p .star := .all (.all (.arr kw kw))

/-- Under x at W(R,S), use x at (t,R(J(t))) as the argument of
x at (J(t),S(J(J(t)))). The two intermediate types coincide. -/
private theorem supplier : F1.HasType d g guard p := by
  apply F1.HasType.gen
  apply F1.HasType.gen
  apply F1.HasType.lam kw
  let scope := un :: un :: d
  have x : F1.HasType scope (W :: (g.map (Ty.rename Nat.succ)).map (Ty.rename Nat.succ))
      (.var 0) W := .var rfl kw
  have r : F1.HasKind scope (.var 1) un := .var rfl
  have s : F1.HasKind scope (.var 0) un := .var rfl
  have t : F1.HasKind scope bottom .star := .all (.var rfl)
  have j := F1.HasKind.arr t (.app r t)
  have jj := F1.HasKind.arr j (.app r j)
  have value := F1.HasType.inst (.inst x t) (.app r j)
  have op := F1.HasType.inst (.inst x j) (.app s jj)
  have xx := F1.HasType.app op value
  exact .app (.lam (F1.Boundary.typing_is_proper xx) (.var rfl kw)) xx

private abbrev kinds : List Kind := [.star,.star,.star,.star]
private abbrev ctx := [p,bottom]
private abbrev B := L (.var 1) (.var 1) (.var 0)
private abbrev idRow := Ty.all .star (.all .star (.arr B B))
private abbrev idTy := Ty.abs .star (.var 0)

/-- The first call chooses both unary constructors to be identity.
At this instance the inspecting function can pass I to its argument. -/
private theorem inner : F1.HasType kinds ctx (.app (.var 0) probe) idRow := by
  have a : F1.HasKind (.star :: .star :: kinds) (.var 1) .star := .var rfl
  have c : F1.HasKind (.star :: .star :: kinds) (.var 0) .star := .var rfl
  have b := F1.HasKind.arr (.arr a a) c
  have kb : F1.HasKind kinds idRow .star := .all (.all (.arr b b))
  have x : F1.HasType (.star :: .star :: kinds) (B :: ctx) (.var 0) B := .var rfl b
  have hd : F1.HasType kinds ctx probe idRow :=
    .gen (.gen (.lam b (.app (.lam c (.var rfl b)) (.app x (.lam a (.var rfl a))))))
  have fn : F1.HasType kinds ctx (.var 0) p := .var rfl kp
  have idK : F1.HasKind kinds idTy un := .abs (.var rfl)
  have ri := F1.HasType.inst (.inst fn idK) idK
  have ra := F1.HasKind.app (F1.HasKind.abs (F1.HasKind.var (i := 0) (k := .star) (by rfl))) a
  have lk := F1.HasKind.arr (.arr a ra) c
  have cv : F1.Conv (.star :: .star :: kinds) .star (L (.var 1) (.app idTy (.var 1)) (.var 0)) B :=
    .arr (.arr (.refl a) (.beta (.var rfl) a a)) (.refl c)
  have ret := F1.Conv.trans (F1.Conv.beta (b := .var 0) (.var rfl) lk lk) cv
  have row := F1.Conv.all (q := .star) (F1.Conv.all (q := .star) (.arr cv ret))
  exact .app (.conv ri (.arr row row) (.arr kb kb)) hd

private theorem domain_kind (h : F1.HasKind d (.arr x y) .star) : F1.HasKind d x .star := by
  cases h
  assumption

/-- The second call uses two independent constant type constructors.
Both calls still read p, the same declaration of G. -/
theorem universal : F1.HasType [] [bottom] subject scheme := by
  have f : F1.HasType kinds ctx (.var 0) p := .var rfl kp
  have z : F1.HasType kinds ctx (.var 1) bottom := .var rfl (.all (.var rfl))
  have r : F1.HasKind kinds (.abs .star (.var 3)) un := .abs (.var rfl)
  have s : F1.HasKind kinds (.abs .star (.var 1)) un := .abs (.var rfl)
  have op := F1.HasType.inst (.inst f r) s
  have k := domain_kind (F1.Boundary.typing_is_proper op)
  have mid := F1.HasType.app (.inst z (.arr (F1.Boundary.typing_is_proper inner) k)) inner
  have out := F1.HasType.app op mid
  have a : F1.HasKind kinds (.var 3) .star := .var rfl
  have b : F1.HasKind kinds (.var 2) .star := .var rfl
  have c : F1.HasKind kinds (.var 1) .star := .var rfl
  have d : F1.HasKind kinds (.var 0) .star := .var rfl
  have final := F1.HasType.inst (.inst out a) c
  have arg := F1.HasKind.arr (.arr a (.app r a)) c
  have l := F1.Conv.arr (.arr (.refl a) (.beta (b := .var 3) (.var rfl) a b)) (.refl c)
  have h := F1.HasType.conv final (.arr l (.beta (b := .var 1) (.var rfl) arg d))
    (.arr (.arr (.arr a b) c) d)
  exact .gen (.gen (.gen (.gen (.app (.lam kp h) supplier))))

/-- The four argument choices can be open, polymorphic and unrelated. -/
theorem use_at (ka : F1.HasKind e a .star) (kb : F1.HasKind e b .star)
    (kc : F1.HasKind e c .star) (kd : F1.HasKind e d .star) :
    F1.HasType e [scheme] (.var 0) (.arr (.arr (.arr a b) c) d) := by
  have fn : F1.HasType e [scheme] (.var 0) scheme :=
    .var rfl (Shared.closed_kind (F1.Boundary.typing_is_proper universal))
  let qs : List Kind := [.star,.star,.star,.star]
  have args : SimultaneousInputs.FirstArguments e qs [d,c,b,a] :=
    .cons kd (.cons kc (.cons kb (.cons ka .nil)))
  have kt : F1.HasKind (qs ++ e) (.arr (L (.var 3) (.var 2) (.var 1)) (.var 0)) .star :=
    .arr (.arr (.arr (.var rfl) (.var rfl)) (.var rfl)) (.var rfl)
  exact VectorFamilies.specialize_prefix_dep (ks := qs) (xs := [d,c,b,a])
    ⟨inferInstance,inferInstance,inferInstance,inferInstance,trivial⟩ args kt fn

/-- An outer quantified prefix is allowed. The three displayed arrows
are consecutive. Each payload can itself use arbitrary first-order types. -/
inductive Request : List Kind → Ty → Prop where
  | arrow : F1.HasKind e a .star → F1.HasKind e b .star →
      F1.HasKind e c .star → F1.HasKind e d .star →
      Request e (.arr (.arr (.arr a b) c) d)
  | all : [F1.FirstKind k] → Request (k :: e) t → Request e (.all k t)
  | conv : Request e t → F1.Conv e .star t u → Request e u

theorem serves (req : Request e t) : F1.HasType e [scheme] (.var 0) t := by
  induction req with
  | arrow a b c d => exact use_at a b c d
  | all _ ih => exact .gen ih
  | conv _ cv ih => exact .conv ih cv (F1.conv_wellKinded cv).2

/-- The same scheme works across the whole list, including repeated
requests, with no hypothesis about a shared source declaration. -/
theorem common (requests : ∀ t ∈ xs, Request [] t) :
    CriticalDemands.Common 1 subject xs :=
  ⟨scheme,universal,fun t mem => serves (requests t mem)⟩

/-- One suitable typing of the reduct suffices. Preserve the original
result type, even with trailing arguments or unused copies. -/
theorem restore (first : F1.FirstContext d) (enough : 1 ≤ n)
    (read : CriticalDemands.Reads n b subject d vs t xs)
    (requests : ∀ r ∈ xs, Request [] r) :
    F1.HasType d (CriticalDemands.context n) (Splice.apps (.app (.lam b) subject) vs) t :=
  (read.result first).2.2 (FreeOperand.grow (n := 1) universal enough)
    (fun r mem => serves (requests r mem))

end FrontierResearch.Lowering.ProbeInstances
