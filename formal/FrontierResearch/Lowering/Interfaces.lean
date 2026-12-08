import FrontierResearch.Lowering.Shared

/-! Pass and return high polymorphic schemes as first-class values in a Curry
client. Each scheme has one fixed observation, which may use local type variables.
The result of any computation at scheme type may be instantiated. -/
namespace FrontierResearch.Lowering.Interfaces

open Problem5 Problem5.Omega

structure Scheme (d : List Kind) where
  input : Ty
  inputKind : F1.HasKind d input Rigid.unary
  pattern : Shared.Pattern

/-- Client types include arbitrarily nested arrows between schemes. -/
inductive Interface (d : List Kind) where
  | proper (a : Ty) (kind : F1.HasKind d a .star)
  | scheme (s : Scheme d)
  | arr (a b : Interface d)

def Interface.source : Interface d → Ty
  | .proper a _ => a
  | .scheme s => Shared.highAt s.input s.pattern
  | .arr a b => .arr a.source b.source

def Interface.target : Interface d → Ty
  | .proper a _ => a
  | .scheme s => Shared.lowScheme s.pattern
  | .arr a b => .arr a.target b.target

private theorem Interface.kinding (a : Interface d) :
    HasKind d a.source .star ∧ F1.HasKind d a.target .star := by
  induction a with
  | proper a k => exact ⟨F1.Embedding.hasKind_embed k, k⟩
  | scheme s => exact ⟨Shared.highAt_kind s.inputKind s.pattern, Shared.low_kind s.pattern⟩
  | arr _ _ ia ib => exact ⟨.arr ia.1 ib.1, .arr ia.2 ib.2⟩

def fill : Shared.Pattern → Interface d → Interface d
  | .hole, x => x
  | .arr a b, x => .arr (fill a x) (fill b x)

private theorem fill_src (p : Shared.Pattern) (x : Interface d) :
    (fill p x).source = p.fill x.source := by
  induction p <;> simp_all [fill, Interface.source, Shared.Pattern.fill]

private theorem fill_tgt (p : Shared.Pattern) (x : Interface d) :
    (fill p x).target = p.fill x.target := by
  induction p <;> simp_all [fill, Interface.target, Shared.Pattern.fill]

def atInstance (s : Scheme d) {b : Ty} (hb : F1.HasKind (Rigid.unary :: d) b .star) : Interface d :=
  fill s.pattern (.proper (instantiate b s.input) (F1.Boundary.kind_instantiate hb s.inputKind))

/-- No target term typing is assumed. Schemes may occur in the domain or
codomain of any number of arrows. Only the explicit elimination case chooses a
high instance. A bare term variable may instead be passed at its whole scheme. -/
inductive Client {d : List Kind} : List (Interface d) → Term → Interface d → Prop where
  | var : ctx[i]? = some a → Client ctx (.var i) a
  | lam : Client (a :: ctx) m b → Client ctx (.lam m) (.arr a b)
  | app : Client ctx f (.arr a b) → Client ctx u a → Client ctx (.app f u) b
  | inst : Client ctx m (.scheme s) → (hb : F1.HasKind (Rigid.unary :: d) b .star) →
      Client ctx m (atInstance s hb)
  | conv : Client ctx m (.proper a ka) → Conv a b → (kb : F1.HasKind d b .star) →
      Client ctx m (.proper b kb)

theorem Client.both (h : Client (d := d) ctx m a) :
    HasType d (ctx.map Interface.source) m a.source ∧
    F1.HasType d (ctx.map Interface.target) m a.target := by
  induction h with
  | var hv =>
    exact ⟨.var (by simp [List.getElem?_map, hv]) (Interface.kinding _).1,
      .var (by simp [List.getElem?_map, hv]) (Interface.kinding _).2⟩
  | lam _ ih => exact ⟨.lam (Interface.kinding _).1 ih.1, .lam (Interface.kinding _).2 ih.2⟩
  | app _ _ iF iu => exact ⟨.app iF.1 iu.1, .app iF.2 iu.2⟩
  | @inst ctx m s b _ hb ih =>
    simpa only [atInstance, fill_src, fill_tgt, Interface.source, Interface.target] using
      And.intro (Shared.highAt_use s.inputKind hb ih.1) (Shared.low_use s.pattern s.inputKind hb ih.2)
  | conv _ eq kb ih =>
    exact ⟨.conv ih.1 eq (F1.Embedding.hasKind_embed kb),
      .conv ih.2 (ConversionReflection.reflect_conv (F1.Boundary.typing_is_proper ih.2) kb eq) kb⟩

theorem same_term (hd : F1.FirstContext d) (h : Client (d := d) ctx m a) : F1.Typable m := by
  refine ⟨d, ctx.map Interface.target, a.target, hd, ?_, h.both.2⟩
  intro x hx
  obtain ⟨v, _, rfl⟩ := List.mem_map.mp hx
  exact (Interface.kinding v).2

/-- If the client has no free term variables, its ambient constructor binder
may be generalized in both calculi while preserving the raw term. -/
theorem generalize_closed [F1.FirstKind k] (h : Client (d := k :: d) [] m a) :
    HasType d [] m (.all k a.source) ∧ F1.HasType d [] m (.all k a.target) :=
  ⟨.gen h.both.1, .gen h.both.2⟩

def functionScheme (hg : F1.HasKind d g Rigid.unary) : Interface d :=
  .scheme ⟨g, hg, .arr .hole .hole⟩

private theorem readKind : F1.HasKind (Rigid.unary :: d) Shared.readBody .star :=
  .app (.var rfl) (.all (.arr (.var rfl) (.var rfl)))

def observed (hg : F1.HasKind d g Rigid.unary) : Interface d :=
  .proper (instantiate Shared.readBody g) (F1.Boundary.kind_instantiate readKind hg)

def passAndUse : Term := .lam (.lam (.lam
  (.app (.app (.var 1) (.var 2)) (.app (.var 2) (.var 0)))))

/-- λp c x. c p (p x). One use passes p intact. The other instantiates p. -/
theorem pass_and_use (hg : F1.HasKind d g Rigid.unary) : Client [] passAndUse
    (.arr (functionScheme hg) (.arr (.arr (functionScheme hg) (.arr (observed hg) (observed hg)))
      (.arr (observed hg) (observed hg)))) := by
  repeat apply Client.lam
  have hp : Client [observed hg, .arr (functionScheme hg) (.arr (observed hg) (observed hg)),
      functionScheme hg] (.var 2) (functionScheme hg) := .var rfl
  exact .app (.app (.var rfl) hp) (.app (.inst hp readKind) (.var rfl))

def returnedScheme : Term := .lam (.lam (.lam (.app (.app (.var 1) (.var 2)) (.var 0))))

def returnType (hg : F1.HasKind d g Rigid.unary) : Interface d :=
  .arr (functionScheme hg) (.arr (.arr (functionScheme hg) (functionScheme hg))
    (.arr (observed hg) (observed hg)))

/-- λp f x. (f p) x. The result f p has the whole scheme. Instantiate that
computed result at g ↦ g U before applying it to x. -/
theorem return_and_use (hg : F1.HasKind d g Rigid.unary) :
    Client [] returnedScheme (returnType hg) := by
  repeat apply Client.lam
  have ret : Client [observed hg, .arr (functionScheme hg) (functionScheme hg),
      functionScheme hg] (.app (.var 1) (.var 2)) (functionScheme hg) :=
    .app (.var rfl) (.var rfl)
  exact .app (.inst ret readKind) (.var rfl)

private theorem localUnary : F1.HasKind [Rigid.unary] (.var 0) Rigid.unary := .var rfl

/-- The observation is the locally bound G, kept distinct from the inner H.
Both conclusions close the G binder. -/
theorem locally_bound_observation :
    HasType [] [] returnedScheme (.all Rigid.unary (returnType localUnary).source) ∧
    F1.HasType [] [] returnedScheme (.all Rigid.unary (returnType localUnary).target) :=
  generalize_closed (return_and_use localUnary)

end FrontierResearch.Lowering.Interfaces
