import FrontierResearch.Lowering.IdentitySchemes

/-! A whole-consumer replay principle for one anchored declaration.

The source trace may contain arbitrary kinds, quantifier introductions, and
constructor conversions.  The only restricted nodes are instantiations: a
first-order instantiation is replayed unchanged, while a higher-order one is
allowed only when its subject is a variable whose declaration has an
`IdentitySchemes.Anchor` certificate.  At such a node the complete variable
subderivation is replaced by the trace supplied by `Anchor.trace_lookup`.
-/
namespace FrontierResearch.Lowering.AnchoredConsumer

open Problem5 Problem5.Omega OmegaTrace
open IdentitySchemes LocalReduction
open ProducersSyntax

abbrev U : Ty := Rigid.unitTy

/-- A target declaration is either the original declaration or the closed
replacement `U`, with an anchor certificate for the original declaration. -/
def Rel (new old : Ty) : Prop :=
  new = old ∨ (new = U ∧ IdentitySchemes.Anchor old)

/-- Pointwise relation between source and replacement term contexts. -/
def CtxRel (g out : List Ty) : Prop :=
  ∀ {i : Nat} {a : Ty}, g[i]? = some a →
    ∃ b, out[i]? = some b ∧ Rel b a

private theorem unit_rename : U.rename Nat.succ = U := by
  rfl

private theorem Rel.shift {new old : Ty} (h : Rel new old) :
    Rel (new.rename Nat.succ) (old.rename Nat.succ) := by
  rcases h with same | marked
  · exact Or.inl (congrArg (fun t => t.rename Nat.succ) same)
  · right
    exact ⟨by rw [marked.1, unit_rename], marked.2.shift⟩

private theorem CtxRel.lam {g out : List Ty} (h : CtxRel g out) (a : Ty) :
    CtxRel (a :: g) (a :: out) := by
  intro i b look
  cases i with
  | zero => cases look; exact ⟨a, rfl, Or.inl rfl⟩
  | succ i => exact h look

private theorem CtxRel.gen {g out : List Ty} (h : CtxRel g out) (_q : Kind) :
    CtxRel (g.map (Ty.rename Nat.succ)) (out.map (Ty.rename Nat.succ)) := by
  intro i a look
  rw [List.getElem?_map] at look
  obtain ⟨old, hold, rfl⟩ := Option.map_eq_some_iff.mp look
  obtain ⟨new, hnew, relation⟩ := h hold
  exact ⟨new.rename Nat.succ, Finite.map_getElem? _ hnew, relation.shift⟩

/-! `Admissible` records exactly where the unrestricted Fω instantiation rule
is used.  A marked node may contain any trace below its variable; the whole
subderivation is discarded and replayed from the corresponding `U` lookup.
The index `out` occurs in the constructors, not in the source trace. -/
set_option linter.unusedVariables false in
inductive Admissible :
    {d : List Kind} → {g out : List Ty} → {m : Term} → {a : Ty} →
    (Trace d g m a) → Prop where
  | var {d g out i a} (look : g[i]? = some a) (hk : HasKind d a .star) :
      Admissible (out := out) (.var look hk)
  | lam {d g out m a b} (hk : HasKind d a .star)
      {body : Trace d (a :: g) m b} :
      Admissible (out := a :: out) body →
      Admissible (out := out) (.lam hk body)
  | app {d g out m n a b}
      {fn : Trace d g m (.arr a b)} {arg : Trace d g n a} :
      Admissible (out := out) fn → Admissible (out := out) arg →
      Admissible (out := out) (.app fn arg)
  | gen {d : List Kind} {g out : List Ty} {m : Term} {q : Kind} {b : Ty}
      {body : Trace (q :: d) (g.map (Ty.rename Nat.succ)) m b} :
      Admissible (out := out.map (Ty.rename Nat.succ)) body →
      Admissible (out := out) (.gen body)
  | inst_first {d g out m q b a}
      {body : Trace d g m (.all q b)} (ha : HasKind d a q)
      (hq : F1.firstKind q = true) :
      Admissible (out := out) body →
      Admissible (out := out) (.inst body ha)
  | inst_marked {d g out q b a i p}
      {body : Trace d g (.var i) (.all q b)} (ha : HasKind d a q)
      (hq : F1.firstKind q = false) (cert : IdentitySchemes.Anchor p)
      (fromP : g[i]? = some p) (fromU : out[i]? = some U) :
      Admissible (out := out) (.inst body ha)
  | conv {d g out m a b} {body : Trace d g m a}
      (cv : Conv a b) (hk : HasKind d b .star) :
      Admissible (out := out) body →
      Admissible (out := out) (.conv body cv hk)

private theorem replay
    {d : List Kind} {g out : List Ty} {m : Term} {a : Ty}
    (t : Trace d g m a) (ok : Admissible (out := out) t) (env : CtxRel g out) :
    ∃ tr : Trace d out m a, firstOnly tr = true := by
  induction ok with
  | var look hk =>
    obtain ⟨b, here, relation⟩ := env look
    rcases relation with same | marked
    · subst b
      exact ⟨.var here hk, rfl⟩
    · obtain ⟨tr, good⟩ := IdentitySchemes.Anchor.trace_lookup marked.2
        look (Trace.var look hk).typing (by simpa [marked.1] using here)
      exact ⟨tr, good⟩
  | @lam d g out m a b hk body ok ih =>
    obtain ⟨tr, good⟩ := ih (CtxRel.lam env a)
    exact ⟨.lam hk tr, good⟩
  | @app d g out m n a b fn arg okFn okArg ihFn ihArg =>
    obtain ⟨tf, hf⟩ := ihFn env
    obtain ⟨ta, ha⟩ := ihArg env
    exact ⟨.app tf ta, by simp [firstOnly, hf, ha]⟩
  | @gen d g out m q b body ok ih =>
    obtain ⟨tr, good⟩ := ih (CtxRel.gen env q)
    exact ⟨.gen tr, good⟩
  | @inst_first d g out m q b a body ha hq ok ih =>
    obtain ⟨tr, good⟩ := ih env
    exact ⟨.inst tr ha, by simp [firstOnly, good, hq]⟩
  | @inst_marked d g out q b a i p body ha hq cert fromP fromU =>
    obtain ⟨tr, good⟩ := cert.trace_lookup fromP (Trace.inst body ha).typing fromU
    exact ⟨tr, good⟩
  | @conv d g out m a b body cv hk ok ih =>
    obtain ⟨tr, good⟩ := ih env
    exact ⟨.conv tr cv hk, good⟩

/-- An admissible trace can be replayed in the replacement context without
changing its term or requested result type. -/
theorem replay_trace
    {d : List Kind} {g out : List Ty} {m : Term} {a : Ty}
    (t : Trace d g m a) (ok : Admissible (out := out) t) (env : CtxRel g out) :
    ∃ tr : Trace d out m a, firstOnly tr = true :=
  replay t ok env

/-- The trace replay gives F₁ typability as soon as the replacement context is
well-kinded in Fω.  The ambient kind context, kind abstractions, and
conversion paths remain unrestricted. -/
theorem typable
    {d : List Kind} {g out : List Ty} {m : Term} {a : Ty}
    (t : Trace d g m a) (ok : Admissible (out := out) t) (env : CtxRel g out)
    (wf : ∀ x ∈ out, HasKind d x .star) : F1.Typable m := by
  obtain ⟨tr, good⟩ := replay_trace t ok env
  exact (LocalReduction.typable_iff_ordinary_proof m).mpr ⟨d, out, a, wf, tr, good⟩

/-- Restore the outer application to I after replacing its binder's declaration.
The body may use the binder any number of times. Other marked assumptions
can also change under the ambient context relation. -/
theorem identity_beta_trace (cert : Anchor p) (env : CtxRel g out)
    (src : Trace d (p :: g) body a) (ok : Admissible (out := U :: out) src) :
    ∃ target : Trace d out (.app (.lam body) Term.identity) a, firstOnly target = true := by
  have rel : CtxRel (p :: g) (U :: out) := by
    intro i old look
    cases i with
    | zero => cases look; exact ⟨U, rfl, Or.inr ⟨rfl, cert⟩⟩
    | succ i =>
      obtain ⟨new, here, h⟩ := env (show g[i]? = some old from look)
      exact ⟨new, here, h⟩
  obtain ⟨b, good⟩ := replay_trace src ok rel
  have ku : HasKind d U .star := .all (.arr (.var rfl) (.var rfl))
  let id : Trace d out Term.identity U := .gen (.lam (.var rfl) (.var rfl (.var rfl)))
  exact ⟨.app (.lam ku b) id, by simpa [firstOnly, id] using good⟩

/-- An executable check on the old binder's type and the source-trace
condition suffice for F₁ typability of the original, unreduced application. -/
theorem identity_beta (kp : HasKind d p .star) (accepted : accepts kp = true)
    (env : CtxRel g out) (wf : ∀ x ∈ out, HasKind d x .star)
    (src : Trace d (p :: g) body a) (ok : Admissible (out := U :: out) src) :
    F1.Typable (.app (.lam body) Term.identity) := by
  obtain ⟨tr, good⟩ := identity_beta_trace ((accepts_iff_anchor kp).mp accepted) env src ok
  exact (typable_iff_ordinary_proof _).mpr ⟨d, out, a, wf, tr, good⟩

/-! A concrete high-order consumer.  `p` is the type
`∀H:(★→★)→★. H I → H I`, so the identity declaration has a genuine
higher-order instantiation at every use. -/

def inputTy : Ty := .abs .star (.var 0)

def p : Ty :=
  .all Rigid.high
    (.arr (.app (.var 0) inputTy) (.app (.var 0) inputTy))

private theorem input_kind : HasKind [Rigid.high] inputTy Rigid.unary :=
  .abs (.var rfl)

private theorem p_kind : HasKind [] p .star := by
  exact .all (.arr (.app (.var rfl) input_kind) (.app (.var rfl) input_kind))

private theorem p_identity : HasType [] [] Term.identity p := by
  apply HasType.gen
  apply HasType.lam
  · exact .app (.var rfl) input_kind
  · exact .var rfl (.app (.var rfl) input_kind)

private theorem p_atomic_use :
    HasType [Kind.star] [p] (.var 0) (.arr (.var 0) (.var 0)) := by
  have pk : HasKind [Kind.star] p .star := by
    exact omega_rename p_kind (r := Nat.succ) (fun {_ _} look => look)
  have source : HasType [Kind.star] [p] (.var 0) p := .var rfl pk
  let constant : Ty := .abs Rigid.unary (.var 1)
  have constant_kind : HasKind [Kind.star] constant Rigid.high := .abs (.var rfl)
  have used := HasType.inst source constant_kind
  exact .conv used (.arr .beta .beta) (.arr (.var rfl) (.var rfl))

private theorem p_anchor : IdentitySchemes.Anchor p :=
  IdentitySchemes.of_atomic_use p_identity (by rfl) p_atomic_use

private def constantU : Ty := .abs Rigid.unary U

private theorem constantU_kind : HasKind [] constantU Rigid.high :=
  .abs (.all (.arr (.var rfl) (.var rfl)))

private theorem p_to_UU :
    Conv (instantiate (Ty.arr (.app (.var 0) inputTy) (.app (.var 0) inputTy)) constantU)
      (.arr U U) :=
  .arr .beta .beta

private def pFunction : Trace [] [p] (.var 0) (.arr U U) := by
  have raw : Trace [] [p] (.var 0)
      (instantiate (Ty.arr (.app (.var 0) inputTy) (.app (.var 0) inputTy)) constantU) :=
    .inst (.var rfl p_kind) constantU_kind
  exact .conv raw p_to_UU (.arr (by exact .all (.arr (.var rfl) (.var rfl)))
    (by exact .all (.arr (.var rfl) (.var rfl))))

private theorem pFunctionOK : Admissible (out := [U]) pFunction := by
  exact Admissible.conv p_to_UU
    (HasKind.arr (.all (.arr (.var rfl) (.var rfl)))
      (.all (.arr (.var rfl) (.var rfl))))
    (Admissible.inst_marked constantU_kind (by decide) p_anchor (by rfl) (by rfl))

private def identityU : Trace [] [p] Term.identity U := by
  exact .gen (.lam (.var rfl) (.var rfl (.var rfl)))

private theorem identityUOK : Admissible (out := [U]) identityU := by
  exact Admissible.gen
    (Admissible.lam (HasKind.var (i := 0) rfl)
      (Admissible.var (i := 0) rfl (HasKind.var (i := 0) rfl)))

/-- The marked declaration is used twice in one neutral application spine. -/
def duplicatedBody : Term :=
  .app (.var 0) (.app (.var 0) Term.identity)

private def duplicatedTrace : Trace [] [p] duplicatedBody U := by
  exact .app pFunction (.app pFunction identityU)

def highCount : Trace d g m a → Nat
  | .var _ _ => 0
  | .lam _ body | .gen body | .conv body _ _ => highCount body
  | .app fn arg => highCount fn + highCount arg
  | @Trace.inst _ _ _ q _ _ body _ =>
      highCount body + if F1.firstKind q then 0 else 1

theorem duplicated_source_has_two_high_uses :
    highCount duplicatedTrace = 2 ∧ firstOnly duplicatedTrace = false := by
  decide

private theorem duplicatedOK : Admissible (out := [U]) duplicatedTrace := by
  exact .app pFunctionOK (.app pFunctionOK identityUOK)

private theorem p_to_U_context : CtxRel [p] [U] := by
  intro i a look
  cases i
  · cases look
    exact ⟨U, rfl, Or.inr ⟨rfl, p_anchor⟩⟩
  · simp at look

private theorem unit_kind (d : List Kind) : HasKind d U .star :=
  .all (.arr (.var rfl) (.var rfl))

theorem duplicated_body_typable : F1.Typable duplicatedBody := by
  exact typable duplicatedTrace duplicatedOK p_to_U_context (by
    intro x hx
    simp at hx
    subst x
    exact unit_kind _)

private def fullTerm : Term := .app (.lam duplicatedBody) Term.identity

private def p_identity_trace : Trace [] [] Term.identity p := by
  exact .gen (.lam (.app (.var rfl) input_kind)
    (.var rfl (.app (.var rfl) input_kind)))

private def fullSource : Trace [] [] fullTerm U := by
  exact .app (.lam p_kind duplicatedTrace) p_identity_trace

private theorem fullTarget_exists :
    ∃ tr : Trace [] [] fullTerm U, firstOnly tr = true := by
  exact identity_beta_trace p_anchor (fun look => by simp at look) duplicatedTrace duplicatedOK

theorem duplicated_closed_control :
    Omega.Typable (.app (.lam duplicatedBody) Term.identity) ∧
    F1.Typable (.app (.lam duplicatedBody) Term.identity) := by
  refine ⟨⟨[], [], U, by simp, fullSource.typing⟩, ?_⟩
  obtain ⟨target, good⟩ := fullTarget_exists
  apply (LocalReduction.typable_iff_ordinary_proof fullTerm).mpr
  exact ⟨[], [], U, by simp, target, good⟩

/-! A deliberately out-of-scope control: the same replacement machinery does
not accept a high instantiation whose subject is an application rather than a
marked variable. -/

def badHigh : Term := .app Term.identity Term.identity

private def SiteSafe : Trace d g m a → Prop
  | .var _ _ => True
  | .lam _ body => SiteSafe body
  | .app fn arg => SiteSafe fn ∧ SiteSafe arg
  | .gen body => SiteSafe body
  | @Trace.inst _ _ _ q _ _ body _ =>
      if F1.firstKind q then SiteSafe body
      else ∃ i p, IdentitySchemes.Anchor p ∧ m = .var i ∧ g[i]? = some p
  | .conv body _ _ => SiteSafe body

private theorem admissible_siteSafe {t : Trace d g m a}
    (h : Admissible (out := out) t) : SiteSafe t := by
  induction h with
  | var => trivial
  | lam _ _ ih => exact ih
  | app _ _ ihFn ihArg => exact ⟨ihFn, ihArg⟩
  | gen _ ih => exact ih
  | inst_first _ hq _ ih => simp [SiteSafe, hq, ih]
  | inst_marked _ hq cert fromP _ =>
    simp [SiteSafe, hq]
    exact ⟨_, _, cert, rfl, fromP⟩
  | conv _ _ _ ih => exact ih

private def identityPP : Trace [] [] Term.identity (.arr p p) := by
  let poly : Trace [] [] Term.identity U :=
    .gen (.lam (HasKind.var (i := 0) rfl)
      (.var (i := 0) rfl (HasKind.var (i := 0) rfl)))
  exact .inst poly p_kind

private def badHighTrace : Trace [] [] badHigh
    (instantiate (Ty.arr (.app (.var 0) inputTy) (.app (.var 0) inputTy)) constantU) := by
  have app : Trace [] [] badHigh p := .app identityPP p_identity_trace
  exact .inst app constantU_kind

theorem badHigh_not_admissible :
    ¬ Admissible (out := []) badHighTrace := by
  intro h
  have safe := admissible_siteSafe h
  simp [SiteSafe, badHighTrace, badHigh, F1.firstKind] at safe

/-- Although the selected trace fails, its raw term I I has the exact F₁ type U. -/
theorem badHigh_first : F1.HasType [] [] badHigh U := by
  have ku : F1.HasKind [] U .star := .all (.arr (.var rfl) (.var rfl))
  exact .app (.inst F1.polymorphicIdentity ku) F1.polymorphicIdentity

end FrontierResearch.Lowering.AnchoredConsumer
