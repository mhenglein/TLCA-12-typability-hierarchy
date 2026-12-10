import FrontierResearch.Lowering.AnchoredConsumer
import FrontierResearch.Lowering.SpliceOmega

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

/-! Replace the leaf variable in an ordinary lookup trace by an arbitrary
ordinary proof of `m : U`.  `LocalReduction.under_kind` lifts that one proof through
each enclosing kind generalisation. -/
private theorem splice_aux
    {d : List Kind} {out dummy : List Ty} {z : Nat} {m : Term} {s : Term} {t : Ty}
    (base : Trace d out m U) (base_ok : firstOnly base = true)
    (lookup : Trace d dummy s t) (hs : s = .var z)
    (lookup_ok : firstOnly lookup = true)
    (fromU : dummy[z]? = some U) :
    ∃ result : Trace d out m t, firstOnly result = true := by
  induction lookup generalizing z out with
  | var look hk =>
    cases hs
    obtain rfl := Option.some.inj (look.symm.trans fromU)
    exact ⟨base, base_ok⟩
  | lam hk body ih =>
    cases hs
  | app fn arg ihFn ihArg =>
    cases hs
  | @gen k d m' b g body ih =>
    have mapped : (List.map (Ty.rename Nat.succ) g)[z]? = some U := by
      rw [List.getElem?_map]
      exact Option.map_eq_some_iff.mpr ⟨U, fromU, by rfl⟩
    obtain ⟨base', base_ok'⟩ := LocalReduction.under_kind base base_ok k
    obtain ⟨result, good⟩ := ih base' base_ok' hs
      (by simpa [firstOnly] using lookup_ok) mapped
    exact ⟨.gen result, good⟩
  | inst body ha ih =>
    have pieces := Bool.and_eq_true_iff.mp lookup_ok
    obtain ⟨result, good⟩ := ih base base_ok hs pieces.1 fromU
    exact ⟨.inst result ha, by simp [firstOnly, good, pieces.2]⟩
  | conv body cv hk ih =>
    obtain ⟨result, good⟩ := ih base base_ok hs
      (by simpa [firstOnly] using lookup_ok) fromU
    exact ⟨.conv result cv hk, good⟩

private theorem splice_lookup
    {d : List Kind} {out dummy : List Ty} {z : Nat} {m : Term} {t : Ty}
    (base : Trace d out m U) (base_ok : firstOnly base = true)
    (lookup : Trace d dummy (.var z) t) (lookup_ok : firstOnly lookup = true)
    (fromU : dummy[z]? = some U) :
    ∃ result : Trace d out m t, firstOnly result = true :=
  splice_aux base base_ok lookup rfl lookup_ok fromU

/-! `ComputedAdmissible` records the evidence for rewriting each source rule.  Ordinary and
first-order instantiations are structural.  A high instantiation at a
computed subject carries one ordinary target trace at `U`, an exact target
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
      {q : Kind} {b a : Ty}
      {body : Trace d g m (.all q b)} (ha : HasKind d a q)
      (hq : F1.firstKind q = false)
      (target_kind : HasKind d (instantiate b a) .star)
      (accepted : accepts target_kind = true)
      (ordinary : Trace d out m U) (ordinary_ok : firstOnly ordinary = true) :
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
  | @inst_computed d g out m q b a body ha hq target_kind accepted ordinary ordinary_ok =>
    have exact_lookup : HasType d [U] (.var 0) (instantiate b a) :=
      (accepts_iff_lookup (g := [U]) (i := 0) target_kind rfl).mp accepted
    obtain ⟨lookup, lookup_ok⟩ :=
      unit_anchor.trace_lookup (g := [U]) (j := 0) (d := d) (out := [U]) (z := 0)
        (show [U][0]? = some U from rfl) exact_lookup
        (show [U][0]? = some U from rfl)
    obtain ⟨result, result_ok⟩ :=
      splice_lookup ordinary ordinary_ok lookup lookup_ok rfl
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

/-- Check a raw application tree. Each leaf must be the identity lambda or
a variable whose replacement declaration is U. -/
def identityTree (out : List Ty) : Term → Bool
  | .var i => out[i]? == some U
  | .lam body => decide (body = .var 0)
  | .app fn arg => identityTree out fn && identityTree out arg

theorem identityTree_ordinary (d : List Kind) (ok : identityTree out m = true) :
    ∃ t : Trace d out m U, firstOnly t = true := by
  induction m with
  | var i =>
    have here : out[i]? = some U := by simpa [identityTree] using ok
    exact ⟨.var here (unit_kind d), rfl⟩
  | lam body =>
    have same : body = .var 0 := by simpa [identityTree] using ok
    subst body
    exact ⟨.gen (.lam (.var rfl) (.var rfl (.var rfl))), rfl⟩
  | app fn arg ihFn ihArg =>
    obtain ⟨fnOk, argOk⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨f, hf⟩ := ihFn fnOk
    obtain ⟨x, hx⟩ := ihArg argOk
    exact ⟨.app (.inst f (unit_kind d)) x,
      Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨hf, rfl⟩, hx⟩⟩

/-- The mixed-tree rule checks the ordinary provider directly from syntax. -/
theorem ComputedAdmissible.of_identityTree {body : Trace d g m (.all q b)}
    (ha : HasKind d a q) (high : F1.firstKind q = false)
    (proper : HasKind d (instantiate b a) .star) (accepted : accepts proper = true)
    (tree : identityTree out m = true) :
    ComputedAdmissible (out := out) (.inst body ha) := by
  obtain ⟨provider, good⟩ := identityTree_ordinary d tree
  exact .inst_computed ha high proper accepted provider good

private theorem closedTree_steps (tree : ClosedTree) :
    Subject.Steps tree.term Term.identity := by
  induction tree with
  | identity => exact .refl _
  | app fn arg ihFn ihArg =>
    have toPair : Subject.Steps (.app fn.term arg.term)
        (.app Term.identity Term.identity) :=
      Subject.Steps.under_app ihFn ihArg
    exact toPair.trans (.cons (.beta (.var 0) Term.identity) (.refl _))

/-! A closed identity tree reduces to I, so every type of the tree is a type
of I. Conversely, if I has T, then I also has T → T, by typing its
parameter at T. The induction hypotheses assign T → T and T to the two
children. This works in any well-kinded context, even if T mentions it. -/
theorem closedTree_iff_identity_f1_in (tree : ClosedTree) (wf : SubjectPreservation.WellFormed d g)
    (T : Ty) : F1.HasType d g tree.term T ↔ F1.HasType d g Term.identity T := by
  induction tree generalizing T with
  | identity => exact Iff.rfl
  | app fn arg ihFn ihArg =>
    constructor
    · exact fun h => SubjectPreservation.typing_steps h wf (closedTree_steps (.app fn arg))
    · intro h
      have kt := F1.Boundary.typing_is_proper h
      have idArrow : F1.HasType d g Term.identity (.arr T T) := .lam kt (.var rfl kt)
      exact .app ((ihFn _).mpr idArrow) ((ihArg _).mpr h)

theorem closedTree_iff_identity_omega_in (tree : ClosedTree) (wf : ∀ t ∈ g, HasKind d t .star)
    (T : Ty) : HasType d g tree.term T ↔ HasType d g Term.identity T := by
  induction tree generalizing T with
  | identity => exact Iff.rfl
  | app fn arg ihFn ihArg =>
    constructor
    · exact fun h => SpliceOmega.typing_steps h wf (closedTree_steps (.app fn arg))
    · intro h
      have kt := LocalKinding.proper h
      have idArrow : HasType d g Term.identity (.arr T T) := .lam kt (.var rfl kt)
      exact .app ((ihFn _).mpr idArrow) ((ihArg _).mpr h)

theorem closedTree_iff_identity_f1 (tree : ClosedTree) (T : Ty) :
    F1.HasType [] [] tree.term T ↔ F1.HasType [] [] Term.identity T :=
  closedTree_iff_identity_f1_in tree (by simp [SubjectPreservation.WellFormed]) T

theorem closedTree_iff_identity_omega (tree : ClosedTree) (T : Ty) :
    HasType [] [] tree.term T ↔ HasType [] [] Term.identity T :=
  closedTree_iff_identity_omega_in tree (by simp) T

/-! A computed open subject.  It is a beta-redex whose argument is the marked
declaration, so it is not the variable-only boundary in C066. -/
def openComputed : Term := .app (.lam (.var 0)) (.var 0)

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
    ComputedAdmissible (out := []) computedHighTrace := by
  exact .of_identityTree highConstantUKind (by decide) computedHighTargetKind computedHighAccepted rfl

private theorem empty_to_empty : AnchoredConsumer.CtxRel [] [] := by
  intro i a look
  simp at look

private theorem empty_context_wf : ∀ x ∈ ([] : List Ty), HasKind [] x .star := by
  intro x hx
  simp at hx

private theorem unit_context_wf : ∀ x ∈ ([U] : List Ty), HasKind [] x .star := by
  intro x hx
  simp at hx
  subst x
  exact unit_kind []

/-! This is the first genuinely computed high-site control: the selected
high instantiation acts on `I I`, not on a variable.  The `[U]` context is an
internal lookup scaffold only; the public judgment and ordinary proof use
`out = []`. -/
theorem computed_high_typable : F1.Typable AnchoredConsumer.badHigh := by
  exact typable computedHighTrace computedHighAdmissible empty_to_empty empty_context_wf

theorem computed_high_exact_empty :
    F1.HasType [] [] AnchoredConsumer.badHigh U :=
  (closedTree_iff_identity_f1 (.app .identity .identity) U).mpr F1.polymorphicIdentity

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
source variable hidden inside a beta-redex.  The raw syntax check supplies
its ordinary proof at U in the replacement context. -/
private theorem openHighAdmissible :
    ComputedAdmissible (out := [U]) openHighTrace := by
  exact .of_identityTree highConstantUKind (by decide) computedHighTargetKind computedHighAccepted rfl

theorem computed_open_typable : F1.Typable openComputed := by
  exact typable openHighTrace openHighAdmissible p_to_unit_context unit_context_wf

end FrontierResearch.Lowering.ComputedInstances
