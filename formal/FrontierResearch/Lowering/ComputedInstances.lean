import FrontierResearch.Lowering.AnchoredConsumer

/-! Whole-consumer replay when a higher-order instantiation acts on a
computed subject.

The source trace may use a higher-order instance at an arbitrary term `m`.
The replacement contract supplies, in the target context, an ordinary trace
of the *same* `m` at `U = ∀X.X→X`.  C069 is then applied to the exact type
after the source instance.  Its lookup trace at `U` is spliced with the
ordinary `m : U` trace, so no target type is assumed beyond its ordinary
Omega kind and the executable acceptance test.
-/
namespace FrontierResearch.Lowering.ComputedInstances

open Problem5 Problem5.Omega OmegaTrace
open IdentitySchemes LocalReduction
open AnchoredConsumer
open ProducersSyntax

abbrev U : Ty := Rigid.unitTy

private theorem unit_anchor : IdentitySchemes.Anchor U := by
  have ku : HasKind [] U .star := .all (.arr (.var rfl) (.var rfl))
  have lookup : HasType [] [U] (.var 0) U := .var rfl ku
  have accepted : accepts ku = true :=
    (accepts_iff_lookup (g := [U]) (i := 0) ku rfl).mpr lookup
  exact (accepts_iff_anchor ku).mp accepted

private theorem rel_shift {new old : Ty} (h : AnchoredConsumer.Rel new old) :
    AnchoredConsumer.Rel (new.rename Nat.succ) (old.rename Nat.succ) := by
  rcases h with same | marked
  · exact Or.inl (congrArg (fun t => t.rename Nat.succ) same)
  · right
    exact ⟨by rw [marked.1]; rfl, marked.2.shift⟩

private theorem ctx_lam {g out : List Ty} (h : AnchoredConsumer.CtxRel g out) (a : Ty) :
    AnchoredConsumer.CtxRel (a :: g) (a :: out) := by
  intro i b look
  cases i with
  | zero => cases look; exact ⟨a, rfl, Or.inl rfl⟩
  | succ i => exact h look

private theorem ctx_gen {g out : List Ty} (h : AnchoredConsumer.CtxRel g out) :
    AnchoredConsumer.CtxRel (g.map (Ty.rename Nat.succ)) (out.map (Ty.rename Nat.succ)) := by
  intro i a look
  rw [List.getElem?_map] at look
  obtain ⟨old, hold, rfl⟩ := Option.map_eq_some_iff.mp look
  obtain ⟨new, hnew, relation⟩ := h hold
  exact ⟨new.rename Nat.succ, Finite.map_getElem? _ hnew, rel_shift relation⟩

/-! An ordinary provider is a kind- and context-stable witness for the same
term at `U`.  This is the explicit side condition needed when a lookup trace
passes under implicit kind binders.  Concrete closed identity trees satisfy it
by the syntax-directed traces below; open uses may provide the smaller family
of contexts needed by their consumer. -/
abbrev OrdinaryProvider (m : Term) (z : Nat) : Prop :=
  ∀ {d : List Kind} {out : List Ty},
    out[z]? = some U → ∃ tr : Trace d out m U, firstOnly tr = true

/-! Replace the leaf variable in an ordinary lookup trace by an arbitrary
ordinary proof of `m : U`.  The provider is queried at the exact kind and term
contexts created by each enclosing generalisation. -/
private theorem splice_aux
    {d : List Kind} {out : List Ty} {z : Nat} {m : Term} {s : Term} {t : Ty}
    (ordinary : OrdinaryProvider m z)
    (lookup : Trace d out s t) (hs : s = .var z)
    (lookup_ok : firstOnly lookup = true)
    (fromU : out[z]? = some U) :
    ∃ result : Trace d out m t, firstOnly result = true := by
  induction lookup generalizing z with
  | var look hk =>
    cases hs
    obtain rfl := Option.some.inj (look.symm.trans fromU)
    exact ordinary fromU
  | lam hk body ih =>
    cases hs
  | app fn arg ihFn ihArg =>
    cases hs
  | @gen k d m' b g body ih =>
    have mapped : (List.map (Ty.rename Nat.succ) g)[z]? = some U := by
      rw [List.getElem?_map]
      exact Option.map_eq_some_iff.mpr ⟨U, fromU, by rfl⟩
    obtain ⟨result, good⟩ := ih ordinary hs
      (by simpa [firstOnly] using lookup_ok) mapped
    exact ⟨.gen result, good⟩
  | inst body ha ih =>
    have pieces := Bool.and_eq_true_iff.mp lookup_ok
    obtain ⟨result, good⟩ := ih ordinary hs pieces.1 fromU
    exact ⟨.inst result ha, by simp [firstOnly, good, pieces.2]⟩
  | conv body cv hk ih =>
    obtain ⟨result, good⟩ := ih ordinary hs
      (by simpa [firstOnly] using lookup_ok) fromU
    exact ⟨.conv result cv hk, good⟩

private theorem splice_lookup
    {d : List Kind} {out : List Ty} {z : Nat} {m : Term} {t : Ty}
    (ordinary : OrdinaryProvider m z)
    (lookup : Trace d out (.var z) t) (lookup_ok : firstOnly lookup = true)
    (fromU : out[z]? = some U) :
    ∃ result : Trace d out m t, firstOnly result = true :=
  splice_aux ordinary lookup rfl lookup_ok fromU

/-! `ComputedAdmissible` is the source-side contract.  Ordinary and
first-order instantiations are structural.  A high instantiation at a
computed subject carries an ordinary target trace at `U`, an exact target
kind, and `accepts = true`; it does not assume the target is F₁-well-kinded. -/
set_option linter.unusedVariables false in
inductive ComputedAdmissible :
    {d : List Kind} → {g out : List Ty} → {m : Term} → {a : Ty} →
    Trace d g m a → Prop where
  | var {d g out i a} (look : g[i]? = some a) (hk : HasKind d a .star) :
      ComputedAdmissible (out := out) (.var look hk)
  | lam {d g out m a b} (hk : HasKind d a .star)
      {body : Trace d (a :: g) m b} :
      ComputedAdmissible (out := a :: out) body →
      ComputedAdmissible (out := out) (.lam hk body)
  | app {d g out m n a b}
      {fn : Trace d g m (.arr a b)} {arg : Trace d g n a} :
      ComputedAdmissible (out := out) fn → ComputedAdmissible (out := out) arg →
      ComputedAdmissible (out := out) (.app fn arg)
  | gen {d : List Kind} {g out : List Ty} {m : Term} {q : Kind} {b : Ty}
      {body : Trace (q :: d) (g.map (Ty.rename Nat.succ)) m b} :
      ComputedAdmissible (out := out.map (Ty.rename Nat.succ)) body →
      ComputedAdmissible (out := out) (.gen body)
  | inst_first {d g out m q b a}
      {body : Trace d g m (.all q b)} (ha : HasKind d a q)
      (hq : F1.firstKind q = true) :
      ComputedAdmissible (out := out) body →
      ComputedAdmissible (out := out) (.inst body ha)
  | inst_marked {d g out q b a i p}
      {body : Trace d g (.var i) (.all q b)} (ha : HasKind d a q)
      (hq : F1.firstKind q = false) (cert : IdentitySchemes.Anchor p)
      (fromP : g[i]? = some p) (fromU : out[i]? = some U) :
      ComputedAdmissible (out := out) (.inst body ha)
  | inst_computed {d : List Kind} {g out : List Ty} {m : Term}
      {q : Kind} {b a : Ty} {z : Nat}
      {body : Trace d g m (.all q b)} (ha : HasKind d a q)
      (hq : F1.firstKind q = false)
      (target_kind : HasKind d (instantiate b a) .star)
      (accepted : accepts target_kind = true)
      (fromU : out[z]? = some U)
      (ordinary : OrdinaryProvider m z) :
      ComputedAdmissible (out := out) (.inst body ha)
  | conv {d g out m a b} {body : Trace d g m a}
      (cv : Conv a b) (hk : HasKind d b .star) :
      ComputedAdmissible (out := out) body →
      ComputedAdmissible (out := out) (.conv body cv hk)

private theorem replay
    {d : List Kind} {g out : List Ty} {m : Term} {a : Ty}
    (t : Trace d g m a) (ok : ComputedAdmissible (out := out) t)
    (env : AnchoredConsumer.CtxRel g out) :
    ∃ tr : Trace d out m a, firstOnly tr = true := by
  induction ok with
  | var look hk =>
    obtain ⟨b, here, relation⟩ := env look
    rcases relation with same | marked
    · subst b
      exact ⟨.var here hk, rfl⟩
    · obtain ⟨tr, good⟩ := marked.2.trace_lookup look
        (Trace.var look hk).typing (by simpa [marked.1] using here)
      exact ⟨tr, good⟩
  | @lam d g out m a b hk body ok ih =>
    obtain ⟨tr, good⟩ := ih (ctx_lam env a)
    exact ⟨.lam hk tr, good⟩
  | @app d g out m n a b fn arg okFn okArg ihFn ihArg =>
    obtain ⟨tf, hf⟩ := ihFn env
    obtain ⟨ta, ha⟩ := ihArg env
    exact ⟨.app tf ta, by simp [firstOnly, hf, ha]⟩
  | @gen d g out m q b body ok ih =>
    obtain ⟨tr, good⟩ := ih (ctx_gen env)
    exact ⟨.gen tr, good⟩
  | @inst_first d g out m q b a body ha hq ok ih =>
    obtain ⟨tr, good⟩ := ih env
    exact ⟨.inst tr ha, by simp [firstOnly, good, hq]⟩
  | @inst_marked d g out q b a i p body ha hq cert fromP fromU =>
    obtain ⟨tr, good⟩ := cert.trace_lookup fromP (Trace.inst body ha).typing fromU
    exact ⟨tr, good⟩
  | @inst_computed d g out m q b a z body ha hq target_kind accepted fromU ordinary =>
    have exact_lookup : HasType d out (.var z) (instantiate b a) :=
      (accepts_iff_lookup target_kind fromU).mp accepted
    obtain ⟨lookup, lookup_ok⟩ := unit_anchor.trace_lookup fromU exact_lookup fromU
    obtain ⟨result, result_ok⟩ := splice_lookup ordinary lookup lookup_ok fromU
    exact ⟨result, result_ok⟩
  | @conv d g out m a b body cv hk ok ih =>
    obtain ⟨tr, good⟩ := ih env
    exact ⟨.conv tr cv hk, good⟩

theorem replay_trace
    {d : List Kind} {g out : List Ty} {m : Term} {a : Ty}
    (t : Trace d g m a) (ok : ComputedAdmissible (out := out) t)
    (env : AnchoredConsumer.CtxRel g out) :
    ∃ tr : Trace d out m a, firstOnly tr = true :=
  replay t ok env

theorem typable
    {d : List Kind} {g out : List Ty} {m : Term} {a : Ty}
    (t : Trace d g m a) (ok : ComputedAdmissible (out := out) t)
    (env : AnchoredConsumer.CtxRel g out)
    (wf : ∀ x ∈ out, HasKind d x .star) : F1.Typable m := by
  obtain ⟨tr, good⟩ := replay_trace t ok env
  exact (LocalReduction.typable_iff_ordinary_proof m).mpr ⟨d, out, a, wf, tr, good⟩

/-! Closed identity trees give an unbounded, independently constructible
provider.  The tree depth is not bounded in this definition; each application
is checked by instantiating `U` at `U`. -/
inductive ClosedTree where
  | identity
  | app (fn arg : ClosedTree)

def ClosedTree.term : ClosedTree → Term
  | .identity => Term.identity
  | .app fn arg => .app fn.term arg.term

private theorem unit_kind (d : List Kind) : HasKind d U .star :=
  .all (.arr (.var rfl) (.var rfl))

private theorem unit_kind_f1 (d : List Kind) : F1.HasKind d U .star :=
  .all (.arr (.var rfl) (.var rfl))

private def closedTreeTrace (d : List Kind) (out : List Ty) :
    (tree : ClosedTree) → Trace d out tree.term U
  | .identity => .gen (.lam (.var rfl) (.var rfl (.var rfl)))
  | .app fn arg =>
      .app (.inst (closedTreeTrace d out fn) (unit_kind d))
        (closedTreeTrace d out arg)

private theorem closedTreeTrace_ok (d : List Kind) (out : List Ty)
    (tree : ClosedTree) : firstOnly (closedTreeTrace d out tree) = true := by
  induction tree with
  | identity => rfl
  | app fn arg ihFn ihArg =>
    apply Bool.and_eq_true_iff.mpr
    exact ⟨Bool.and_eq_true_iff.mpr ⟨ihFn, rfl⟩, ihArg⟩

private theorem closedTreeF1 : (tree : ClosedTree) → F1.HasType [] [] tree.term U
  | .identity => F1.polymorphicIdentity
  | .app fn arg =>
      .app (.inst (closedTreeF1 fn) (unit_kind_f1 [])) (closedTreeF1 arg)

theorem closedTree_provider (tree : ClosedTree) :
    OrdinaryProvider tree.term 0 := by
  intro d out fromU
  exact ⟨closedTreeTrace d out tree, closedTreeTrace_ok d out tree⟩

/-! A computed open subject.  It is a beta-redex whose argument is the marked
declaration, so it is not the variable-only boundary in C066. -/
def openComputed : Term := .app (.lam (.var 0)) (.var 0)

private def openComputedTrace (d : List Kind) (out : List Ty)
    (fromU : out[0]? = some U) :
    Trace d out openComputed U := by
  exact .app (.lam (unit_kind d) (.var (i := 0) rfl (unit_kind d)))
    (.var fromU (unit_kind d))

theorem openComputed_provider : OrdinaryProvider openComputed 0 := by
  intro d out fromU
  exact ⟨openComputedTrace d out fromU, rfl⟩

private def highBody : Ty :=
  .arr (.app (.var 0) AnchoredConsumer.inputTy)
    (.app (.var 0) AnchoredConsumer.inputTy)

private def highConstantU : Ty := .abs Rigid.unary U

private theorem highInputKind :
    HasKind [Rigid.high] AnchoredConsumer.inputTy Rigid.unary :=
  .abs (.var rfl)

private theorem highPKind : HasKind [] AnchoredConsumer.p .star := by
  exact .all (.arr (.app (.var rfl) highInputKind)
    (.app (.var rfl) highInputKind))

private theorem highConstantUKind : HasKind [] highConstantU Rigid.high :=
  .abs (.all (.arr (.var rfl) (.var rfl)))

private def identityAtP : Trace [] [] Term.identity AnchoredConsumer.p := by
  apply Trace.gen
  apply Trace.lam
  · exact .app (.var rfl) highInputKind
  · exact .var rfl (.app (.var rfl) highInputKind)

private def identityAtU (d : List Kind) (out : List Ty) :
    Trace d out Term.identity U :=
  .gen (.lam (.var rfl) (.var rfl (.var rfl)))

private def identityAtPP : Trace [] [] Term.identity
    (.arr AnchoredConsumer.p AnchoredConsumer.p) := by
  exact .inst (identityAtU [] []) highPKind

private def computedHighSource : Trace [] [] AnchoredConsumer.badHigh
    AnchoredConsumer.p := by
  exact .app identityAtPP identityAtP

private def computedHighTrace : Trace [] [] AnchoredConsumer.badHigh
    (instantiate highBody highConstantU) := by
  exact .inst computedHighSource highConstantUKind

private theorem highToUU :
    Conv (instantiate highBody highConstantU) (.arr U U) :=
  .arr .beta .beta

private theorem computedHighTargetKind :
    HasKind [] (instantiate highBody highConstantU) .star :=
  LocalKinding.proper computedHighTrace.typing

private theorem computedHighTargetVar :
    HasType [] [U] (.var 0) (instantiate highBody highConstantU) := by
  have atU : HasType [] [U] (.var 0) U := .var rfl (unit_kind [])
  have atUU : HasType [] [U] (.var 0) (.arr U U) :=
    .inst atU (unit_kind [])
  exact .conv atUU highToUU.sym computedHighTargetKind

private theorem computedHighAccepted :
    accepts computedHighTargetKind = true :=
  (accepts_iff_lookup (g := [U]) (i := 0) computedHighTargetKind rfl).mpr
    computedHighTargetVar

private theorem computedHighAdmissible :
    ComputedAdmissible (out := [U]) computedHighTrace := by
  exact .inst_computed highConstantUKind (by decide) computedHighTargetKind
    computedHighAccepted rfl (closedTree_provider (.app .identity .identity))

private theorem empty_to_unit : AnchoredConsumer.CtxRel [] [U] := by
  intro i a look
  simp at look

private theorem unit_context_wf : ∀ x ∈ ([U] : List Ty), HasKind [] x .star := by
  intro x hx
  simp at hx
  subst x
  exact unit_kind []

/-! This is the first genuinely computed high-site control: the selected
high instantiation acts on `I I`, not on a variable.  The `[U]` context is an
internal lookup scaffold; the public conclusion is closed typability, and the
existing exact empty-context judgment is recorded separately below. -/
theorem computed_high_typable : F1.Typable AnchoredConsumer.badHigh := by
  exact typable computedHighTrace computedHighAdmissible empty_to_unit unit_context_wf

theorem computed_high_exact_empty :
    F1.HasType [] [] AnchoredConsumer.badHigh U :=
  closedTreeF1 (.app .identity .identity)

private theorem p_atomic_use_local :
    HasType [Kind.star] [AnchoredConsumer.p] (.var 0)
      (.arr (.var 0) (.var 0)) := by
  have pk : HasKind [Kind.star] AnchoredConsumer.p .star := by
    exact omega_rename highPKind (r := Nat.succ) (fun {_ _} look => look)
  have source : HasType [Kind.star] [AnchoredConsumer.p] (.var 0)
      AnchoredConsumer.p := .var rfl pk
  let constant : Ty := .abs Rigid.unary (.var 1)
  have constant_kind : HasKind [Kind.star] constant Rigid.high := .abs (.var rfl)
  have used := HasType.inst source constant_kind
  exact .conv used (.arr .beta .beta) (.arr (.var rfl) (.var rfl))

private theorem p_anchor_local : IdentitySchemes.Anchor AnchoredConsumer.p :=
  IdentitySchemes.of_atomic_use identityAtP.typing (by rfl) p_atomic_use_local

private def openIdentityFn : Trace [] [AnchoredConsumer.p]
    (.lam (.var 0)) (.arr AnchoredConsumer.p AnchoredConsumer.p) := by
  exact .lam highPKind (.var rfl highPKind)

private def openHighSource : Trace [] [AnchoredConsumer.p] openComputed
    AnchoredConsumer.p := by
  exact .app openIdentityFn (.var rfl highPKind)

private def openHighTrace : Trace [] [AnchoredConsumer.p] openComputed
    (instantiate highBody highConstantU) := by
  exact .inst openHighSource highConstantUKind

private theorem p_to_unit_context : AnchoredConsumer.CtxRel
    [AnchoredConsumer.p] [U] := by
  intro i a look
  cases i with
  | zero => cases look; exact ⟨U, rfl, Or.inr ⟨rfl, p_anchor_local⟩⟩
  | succ i => simp at look

/-! The open control uses the same computed high-site constructor, with the
source variable hidden inside a beta-redex.  Its target provider is explicit,
so the proof does not assume a target type for that high instantiation. -/
private theorem openHighAdmissible :
    ComputedAdmissible (out := [U]) openHighTrace := by
  exact .inst_computed highConstantUKind (by decide) computedHighTargetKind
    computedHighAccepted rfl openComputed_provider

theorem computed_open_typable : F1.Typable openComputed := by
  exact typable openHighTrace openHighAdmissible p_to_unit_context unit_context_wf

end FrontierResearch.Lowering.ComputedInstances
