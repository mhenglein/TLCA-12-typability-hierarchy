import FrontierResearch.Lowering.FiniteApplication
import FrontierResearch.Lowering.SharedLookupExamples

/-! Coordinating the two implicit instantiations at f x. A quantified
operator can accept an operand at a type computed from one shared choice. -/
namespace FrontierResearch.Lowering.ApplicationDependency

open Problem5 Problem5.Omega OpenObservations DomainHeads FiniteClients GenericInterfaceSelectors
open ConversionCore ConversionNormal ConversionKeys

/-- An operator that accepts a value of any proper type and returns b. -/
def acceptsAny (b : Ty) := Ty.all .star (.arr (.var 0) (b.rename Nat.succ))

def body (a b : Ty) := Ty.arr (acceptsAny b) (.arr a b)

/-- Both argument and result types are supplied by the caller of E. -/
def declaration := quantify [.star,.star] (body (.var 0) (.var 1))

private theorem operator_kind (kb : F1.HasKind d b .star) : F1.HasKind d (acceptsAny b) .star :=
  .all (.arr (.var rfl) (F1.Boundary.kind_rename kb (fun h => by simpa using h)))

private theorem read_operator (op : F1.HasType d g f (acceptsAny b)) (ka : F1.HasKind d a .star) :
    F1.HasType d g f (.arr a b) := by
  have used := F1.HasType.inst op ka
  change F1.HasType d g f (.arr a ((b.rename Nat.succ).subst (oneSub a))) at used
  rwa [StateTransition.drop_rename] at used

theorem supplier : F1.HasType [] [] (F1.Q010.numeral 1) declaration := by
  have ka : F1.HasKind [.star,.star] (.var 0) .star := .var rfl
  have kb : F1.HasKind [.star,.star] (.var 1) .star := .var rfl
  exact .gen (.gen (.lam (operator_kind kb) (.lam ka
    (.app (read_operator (.var (i := 1) rfl (operator_kind kb)) ka) (.var (i := 0) rfl ka)))))

/-- This fixed F₁ scheme can be instantiated to the original source even
when its outer parameters, operand type and result type use higher orders. -/
theorem original_lookup (ka : HasKind outer a .star) (kb : HasKind outer b .star) :
    HasType [] [declaration] (.var 0) (quantify outer (body a b)) := by
  have kp := F1.Embedding.hasKind_embed (F1.Boundary.typing_is_proper supplier)
  apply close_over kp
  have actual : Arguments outer [.star,.star] [a,b] := .cons ka (.cons kb .nil)
  exact actual.apply (b := body (.var 0) (.var 1))
    (.var (i := 0) (g := [declaration]) rfl (ProducersSyntax.omega_closed kp))

/-- Specializing a closed F₁ producer back to its original Fω declaration
suffices to cover every exact first-order lookup of that declaration. -/
theorem of_lookup (producer : F1.HasType [] [] m p) (link : HasType [] [p] (.var 0) a) :
    HasType [] [] m a ∧ ∀ {d t}, F1.FirstContext d → F1.HasKind d t .star →
      HasType d [a] (.var 0) t → F1.HasType d [p] (.var 0) t := by
  have kp := F1.Boundary.typing_is_proper producer
  refine ⟨SharedLookup.applyUse (LookupNormalForm.of_hasType link rfl rfl)
    (F1.Embedding.hasType_embed producer),?_⟩
  intro d t ctx kt use
  apply (ExactLookup.variable_iff ctx rfl (Shared.closed_kind kp) kt).mp
  exact replace_from_closed (F1.Embedding.hasKind_embed kp) link use

/-- One declaration works for all callers at once, in their own first-order
contexts. It also supplies a real Fω typing at the given original type. -/
theorem uniform (ka : HasKind outer a .star) (kb : HasKind outer b .star) :
    HasType [] [] (F1.Q010.numeral 1) (quantify outer (body a b)) ∧
      ∀ {d t}, F1.FirstContext d → F1.HasKind d t .star →
        HasType d [quantify outer (body a b)] (.var 0) t →
        F1.HasType d [declaration] (.var 0) t :=
  of_lookup supplier (original_lookup ka kb)

/-- Choose the operand's instantiation first. The operator then receives
the entire resulting type. This works for any first-order operand template. -/
theorem linked_use (kb : F1.HasKind (.star :: d) b .star) (kt : F1.HasKind d t .star)
    (kv : F1.HasKind d v .star) :
    F1.HasType d [.all .star b,acceptsAny t] (.var 1) (.arr (instantiate b v) t) ∧
    F1.HasType d [.all .star b,acceptsAny t] (.var 0) (instantiate b v) ∧
    F1.HasType d [.all .star b,acceptsAny t] (.app (.var 1) (.var 0)) t := by
  have arg : F1.HasType d [.all .star b,acceptsAny t] (.var 0) (instantiate b v) :=
    .inst (.var rfl (.all kb)) kv
  have op := read_operator (F1.HasType.var (i := 1) (g := [.all .star b,acceptsAny t])
    rfl (operator_kind kt)) (F1.Boundary.typing_is_proper arg)
  exact ⟨op,arg,.app op arg⟩

/-- Computing the operator's input after selection commutes with serving
every actual caller, for any number of callers and any first-order template. -/
theorem linked_projection (kb : F1.HasKind (.star :: d) b .star)
    (v : Fin n → Ty) (kv : ∀ i, F1.HasKind d (v i) .star) (i : Fin n) :
    F1.Conv d .star (instantiate b (applyVector (projection i) v)) (instantiate b (v i)) := by
  have eq := selects i v kv
  have kind := F1.conv_wellKinded eq
  apply ConversionReflection.reflect_conv (F1.Boundary.kind_instantiate kb kind.1) (F1.Boundary.kind_instantiate kb kind.2)
  exact LocalKinding.inst_congr .refl (F1.Embedding.conv_embed eq)

private abbrev U := Rigid.unitTy
private abbrev sq (t : Ty) := Ty.arr t t
private abbrev V := sq U
private abbrev choose (s l r : Ty) := Ty.app (.app s l) r
private abbrev separate (s : Ty) := choose s (sq U) (sq V)
private abbrev linked (s : Ty) := sq (choose s U V)
private abbrev arrowChoice := Ty.abs .star (.abs .star (.arr (.var 1) (.var 0)))

/-- Both independent choices agree at each of the two caller projections.
They disagree at another well-kinded selector, the binary arrow constructor. -/
theorem independent_choices_fail :
    Conv (separate (projection (0 : Fin 2))) (linked (projection (0 : Fin 2))) ∧
    Conv (separate (projection (1 : Fin 2))) (linked (projection (1 : Fin 2))) ∧
    F1.HasKind [] arrowChoice (arrows 2 .star) ∧
    (¬ Conv (separate arrowChoice) (linked arrowChoice)) ∧
    (¬ Conv (separate (.var 0)) (linked (.var 0))) := by
  have diff : ¬ Conv (.arr (sq U) (sq V)) (sq (.arr U V)) := fun eq =>
    (by decide : Ty.arr (sq U) (sq V) ≠ sq (.arr U V)) (ObserverPairs.same_normal
      ((isNormal_iff _).1 (by decide)) ((isNormal_iff _).1 (by decide)) eq)
  have fail : ¬ Conv (separate arrowChoice) (linked arrowChoice) := fun eq =>
    diff ((passes_conv 4 (separate arrowChoice)).sym.trans (eq.trans (passes_conv 4 (linked arrowChoice))))
  exact ⟨(passes_conv 4 (separate (projection (0 : Fin 2)))).trans (passes_conv 4 (linked (projection (0 : Fin 2)))).sym,
    (passes_conv 4 (separate (projection (1 : Fin 2)))).trans (passes_conv 4 (linked (projection (1 : Fin 2)))).sym,.abs (.abs (.arr (.var rfl) (.var rfl))),
    fail,fun eq => fail (Rigid.raw_sub eq (oneSub arrowChoice))⟩

/-- A caller whose operator starts with a universal cannot be a row of
the earlier direct family, whose operator starts with an arrow. -/
theorem operator_boundary (outer xs zs : List Kind) (b c : Ty) (vs ws : List Ty) (a t : Ty) :
    ¬ Conv (quantify outer (ApplicationForm.body xs zs b c vs ws)) (body a t) := by
  intro cv
  rcases outer.eq_nil_or_concat with rfl | ⟨rest,k,last⟩
  · obtain ⟨_,l,r⟩ := convJoin cv
    obtain ⟨_,_,e₁,l₁,_⟩ := TraceLowering.star_arrow l
    obtain ⟨_,_,e₂,l₂,_⟩ := TraceLowering.star_arrow r
    obtain ⟨rfl,rfl⟩ := Ty.arr.inj (e₁.symm.trans e₂)
    exact NormalInversion.arrow_not_all ((starToConv l₁).trans (starToConv l₂).sym)
  · rw [last,List.concat_eq_append,IdentityDomainClass.quantify_append] at cv
    exact NormalInversion.arrow_not_all cv.sym


private abbrev highResult := Ty.app (.var 0) (.abs .star (.var 0))
private abbrev higherSource := Ty.all Rigid.high (body U highResult)
private abbrev readAt (t : Ty) := Ty.abs Rigid.unary (.app (.var 0) t)

private theorem kU : F1.HasKind d U .star := .all (.arr (.var rfl) (.var rfl))

/-- Both choices come from actual uses of one higher-order declaration.
The arguments of each resulting function type have closed inhabitants. -/
theorem higher_order_two_calls :
    HasType [] [] (F1.Q010.numeral 1) higherSource ∧
    HasType [] [higherSource] (.var 0) (body U U) ∧
    HasType [] [higherSource] (.var 0) (body U V) ∧
    F1.HasType [] [] Term.identity U ∧
    F1.HasType [] [] (.lam Term.identity) (acceptsAny U) ∧
    F1.HasType [] [] (.lam Term.identity) (acceptsAny V) ∧
    (¬ HasType [] [body U U] (.var 0) (body U V)) ∧
    (¬ HasType [] [body U V] (.var 0) (body U U)) := by
  have source : HasType [] [] (F1.Q010.numeral 1) higherSource :=
    (uniform (outer := [Rigid.high]) (a := U) (b := highResult)
      (F1.Embedding.hasKind_embed kU) (.app (.var rfl) (.abs (.var rfl)))).1
  have var := HasType.var (i := 0) (d := []) (g := [higherSource]) rfl (LocalKinding.proper source)
  have read {t : Ty} (kt : F1.HasKind [] t .star) : HasKind [] (readAt t) Rigid.high :=
    .abs (.app (.var rfl) (F1.Embedding.hasKind_embed (Shared.closed_kind kt)))
  have ktU : F1.HasKind [] U .star := kU
  have ktV := F1.HasKind.arr ktU ktU
  have one : HasType [] [higherSource] (.var 0) (body U U) :=
    .conv (.inst var (read ktU)) (passes_conv 5 _) (F1.Embedding.hasKind_embed
      (.arr (operator_kind ktU) (.arr ktU ktU)))
  have two : HasType [] [higherSource] (.var 0) (body U V) :=
    .conv (.inst var (read ktV)) (passes_conv 5 _) (F1.Embedding.hasKind_embed
      (.arr (operator_kind ktV) (.arr ktU ktV)))
  have different : ¬ Conv (body U U) (body U V) := fun cv =>
    (by decide : body U U ≠ body U V) (ObserverPairs.same_normal
      ((isNormal_iff _).1 (by decide)) ((isNormal_iff _).1 (by decide)) cv)
  exact ⟨source,one,two,F1.polymorphicIdentity,
    .gen (.lam (.var rfl) (.gen (.lam (.var rfl) (.var rfl (.var rfl))))),
    .gen (.lam (.var rfl) (.lam kU (.var rfl kU))),
    fun l => different (SharedLookupExamples.arrow_lookup l),
    fun l => different (SharedLookupExamples.arrow_lookup l).sym⟩

end FrontierResearch.Lowering.ApplicationDependency
