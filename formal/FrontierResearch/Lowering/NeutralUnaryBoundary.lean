import FrontierResearch.Lowering.UnaryBinderBoundary

/-! Passing a unary constructor to a neutral higher-order head differs from
querying that constructor on proper data. Fixed coefficients may use any Fω
operations of proper-input kind, including the ambient high variable. -/
namespace FrontierResearch.Lowering.NeutralUnaryBoundary
open Problem5 Problem5.Omega ArrowObservationAlgebra GenericInterfaceSelectors
open OperationExpressions CanonicalCuts UnaryBinderBoundary

def target (d : Bool) : Ty := .app (.var 0) (input d)
def observer : Ty := .abs Rigid.unary (.app (.var 1) (.var 0))

theorem observer_kind : HasKind [Rigid.high] observer Rigid.high :=
  .abs (.app (.var rfl) (.var rfl))

theorem target_kind (d : Bool) : HasKind [Rigid.high] (target d) .star :=
  .app (.var rfl) (ProducersSyntax.omega_closed (F1.Embedding.hasKind_embed (input_kind d)))

theorem direct (d : Bool) : Conv (.app observer (input d)) (target d) := .beta

private theorem normal (d : Bool) : ConversionNormal.BetaNormal (target d) := by
  cases d <;> exact (ConversionKeys.isNormal_iff _).mp (by decide)

def key (d : Bool) : Operation :=
  .app (.outer 0) (.abs .star (if d then .arr (.bound 0) (.bound 0) else .bound 0))

theorem target_code (d : Bool) :
    ProperCode.encode (target_kind d) = .name (key d) 0 := by
  let v : Value [Rigid.high] := ⟨target d,target_kind d,normal d⟩
  have same : ofKind (target_kind d) = v := ProperInputs.value_ext
    (ObserverPairs.same_normal (ofKind (target_kind d)).normal (normal d) (toNormal _).sym)
  change ProperCode.value (n := 0) (ofKind (target_kind d)) = _
  rw [same]
  change RecursiveCuts.compile [Rigid.high] 0 (target d) _ = _
  rw [RecursiveCuts.compile_ground_node]
  cases d <;> rfl

private theorem argument_of_names (c : Code n 0) {a b : Operation} (different : a ≠ b)
    {u v : Fin n → Code 0 0} (left : c.bind u = .name a 0) (right : c.bind v = .name b 0) :
    ∃ i, c = .arg i := by
  cases c with
  | arg i => exact ⟨i,rfl⟩
  | name op => cases left; cases right; exact False.elim (different rfl)
  | ap f x => cases left

/-- A function of proper inputs can output two different bare operation
names only by passing through the same argument slot at both calls. -/
theorem coordinate (c : Code n 0) {a b : Operation} (different : a ≠ b)
    {u v : Fin n → Code 0 0} (left : c.bind u = .name a 0) (right : c.bind v = .name b 0) :
    ∃ i, u i = .name a 0 ∧ v i = .name b 0 := by
  obtain ⟨i,rfl⟩ := argument_of_names c different left right
  exact ⟨i,left,right⟩

/-- Two distinct bare outputs force the same projection at every other
well-kinded proper input vector in the original ambient context. -/
theorem projection_of_two_names (kf : HasKind ctx f (arrows n .star))
    {u v : Fin n → Ty} (ku : ∀ i, HasKind ctx (u i) .star) (kv : ∀ i, HasKind ctx (v i) .star)
    {a b : Operation} (different : a ≠ b)
    (left : ProperCode.encode (StateTransition.vector_kind kf ku) = .name a 0)
    (right : ProperCode.encode (StateTransition.vector_kind kf kv) = .name b 0) :
    ∃ i, ∀ (w : Fin n → Ty), (∀ j, HasKind ctx (w j) .star) → Conv (applyVector f w) (w i) := by
  obtain ⟨i,eq⟩ := argument_of_names (ProperCode.operator kf) different
    ((ProperCode.call kf ku).trans left) ((ProperCode.call kf kv).trans right)
  refine ⟨i,fun w kw => (ProperCode.encode_iff (StateTransition.vector_kind kf kw) (kw i)).mp ?_⟩
  rw [← ProperCode.call kf kw,eq]
  rfl

/-- Fixed Fω coefficients take any finite number of proper arguments.
The universal case permits *arbitrary* well-kinded bodies at the two probes,
so the result includes every explicit binder in the narrower query syntax. -/
inductive Family (ctx : List Kind) : Type where
  | coeff {n : Nat} (head : Ty) (kind : HasKind ctx head (arrows n .star))
      (args : Fin n → Family ctx) : Family ctx
  | query (a : Family ctx) : Family ctx
  | arrow (a b : Family ctx) : Family ctx
  | universal (k : Kind) (bodies : Bool → Ty) (kind : ∀ d, HasKind (k :: ctx) (bodies d) .star) : Family ctx

def Family.run (e : Family ctx) (d : Bool) : Ty :=
  match e with
  | .coeff head _ args => applyVector head (fun i => (args i).run d)
  | .query a => .app (input d) (a.run d)
  | .arrow a b => .arr (a.run d) (b.run d)
  | .universal k bodies _ => .all k (bodies d)

theorem Family.proper (e : Family ctx) (d : Bool) : HasKind ctx (e.run d) .star := by
  induction e with
  | coeff h kh args ih => exact StateTransition.vector_kind kh ih
  | query a ih => exact .app (ProducersSyntax.omega_closed (F1.Embedding.hasKind_embed (input_kind d))) ih
  | arrow a b ha hb => exact .arr ha hb
  | universal k b kb => exact .all (kb d)

private theorem not_arrow (ha : HasKind ctx a .star) (hb : HasKind ctx b .star) :
    ¬ Conv (.arr a b) (target d) := by
  intro cv
  have eq := ObserverPairs.same_normal (.arr (ofKind ha).normal (ofKind hb).normal) (normal d)
    ((Conv.arr (toNormal ha) (toNormal hb)).sym.trans cv)
  cases eq

private theorem not_all (hb : HasKind (k :: ctx) b .star) : ¬ Conv (.all k b) (target d) := by
  intro cv
  have eq := ObserverPairs.same_normal (.all (ofKind hb).normal) (normal d)
    ((Conv.all (toNormal hb)).sym.trans cv)
  cases eq

/-- Each coefficient is fixed before the unary probe is selected. The
obstruction compares Fω β-convertibility of the original, open output types. -/
theorem no_family (e : Family [Rigid.high]) :
    ¬ (Conv (e.run false) (target false) ∧ Conv (e.run true) (target true)) := by
  induction e with
  | coeff head kh args ih =>
    rintro ⟨l,r⟩
    have atProbe (d : Bool) (h : Conv (applyVector head (fun i => (args i).run d)) (target d)) :
        (ProperCode.operator kh).bind (fun i => ProperCode.encode ((args i).proper d)) = .name (key d) 0 :=
      (ProperCode.call kh (fun i => (args i).proper d)).trans
        (((ProperCode.encode_iff _ _).mpr h).trans (target_code d))
    obtain ⟨i,hi,hj⟩ := coordinate _ (by decide : key false ≠ key true) (atProbe false l) (atProbe true r)
    exact ih i ⟨(ProperCode.encode_iff _ _).mp (hi.trans (target_code false).symm),
      (ProperCode.encode_iff _ _).mp (hj.trans (target_code true).symm)⟩
  | query a ih =>
    intro h
    have beta : Conv (.app (input true) (a.run true)) (.arr (a.run true) (a.run true)) := .beta
    exact not_arrow (a.proper true) (a.proper true) (beta.sym.trans h.2)
  | arrow a b _ _ => exact fun h => not_arrow (a.proper false) (b.proper false) h.1
  | universal k b kb => exact fun h => not_all (kb false) h.1

theorem individual (d : Bool) : ∃ e : Family [Rigid.high], Conv (e.run d) (target d) :=
  ⟨.coeff (n := 0) (target d) (target_kind d) Fin.elim0,.refl⟩

end FrontierResearch.Lowering.NeutralUnaryBoundary
