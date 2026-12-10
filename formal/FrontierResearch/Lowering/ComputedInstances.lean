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
open ConversionCore LocalKinding LocalSubstitution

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

/-! First-order traces can be lifted through a kind binder without changing
the subject.  This local copy keeps #69 self-contained; the same theorem is
also exposed from `LocalReduction` for later consumers. -/
private theorem local_shift_subst_map (g : List Ty) (s : Nat → Ty) :
    (g.map (Ty.rename Nat.succ)).map (Ty.subst (liftSub s)) =
      (g.map (Ty.subst s)).map (Ty.rename Nat.succ) := by
  induction g with
  | nil => rfl
  | cons a g ih =>
    simp only [List.map_cons, ih, List.cons.injEq, and_true]
    rw [tySR, tyRS]
    rfl

private theorem local_substitute (tr : Trace d g m a) (ok : firstOnly tr = true)
    {s : Nat → Ty} (vs : Valid d e s) :
    ∃ v : Trace e (g.map (Ty.subst s)) m (a.subst s), firstOnly v = true := by
  induction tr generalizing e s with
  | var here hk =>
    exact ⟨.var (Finite.map_getElem? _ here) (kind_subst hk vs), rfl⟩
  | lam hk body ih =>
    obtain ⟨b, good⟩ := ih ok vs
    exact ⟨.lam (kind_subst hk vs) b, good⟩
  | app f u hf hu =>
    obtain ⟨ofn, fx⟩ := hf (Bool.and_eq_true_iff.mp ok).1 vs
    obtain ⟨arg, ux⟩ := hu (Bool.and_eq_true_iff.mp ok).2 vs
    exact ⟨.app ofn arg, Bool.and_eq_true_iff.mpr ⟨fx, ux⟩⟩
  | @gen k d g m b body ih =>
    have hb := ih ok (LocalSubstitution.lift_valid (q := k) vs)
    rw [local_shift_subst_map] at hb
    obtain ⟨v, good⟩ := hb
    exact ⟨.gen v, good⟩
  | inst body ha ih =>
    have ⟨f, k⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨v, good⟩ := ih f vs
    rw [instSub]
    exact ⟨.inst v (kind_subst ha vs), Bool.and_eq_true_iff.mpr ⟨good, k⟩⟩
  | conv body cv hk ih =>
    obtain ⟨v, good⟩ := ih ok vs
    exact ⟨.conv v (Rigid.raw_sub cv s) (kind_subst hk vs), good⟩

private theorem local_under_kind (tr : Trace d g m a) (ok : firstOnly tr = true)
    (q : Kind) :
    ∃ v : Trace (q :: d) (g.map (Ty.rename Nat.succ)) m (a.rename Nat.succ),
      firstOnly v = true := by
  have h := local_substitute (e := q :: d) (s := fun i => Ty.var (i + 1)) tr ok
    (fun {i k} look => HasKind.var (i := i + 1) (by simpa using look))
  have same : Ty.subst (fun i => Ty.var (i + 1)) = Ty.rename Nat.succ :=
    funext (fun t => ConversionNormal.substVarRename t Nat.succ)
  rw [← same]
  exact h

/-! Replace the leaf variable in an ordinary lookup trace by an arbitrary
ordinary proof of `m : U`.  `local_under_kind` lifts that one proof through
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
    have lifted :
        ∃ v : Trace (k :: d) (List.map (Ty.rename Nat.succ) out) m U,
          firstOnly v = true := by
      have hU : U.rename Nat.succ = U := by rfl
      obtain ⟨baseLift, base_ok'⟩ := local_under_kind base base_ok k
      cases hU
      exact ⟨baseLift, base_ok'⟩
    obtain ⟨base', base_ok'⟩ := lifted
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

/-! `ComputedAdmissible` is the source-side contract.  Ordinary and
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

private theorem closedTree_steps (tree : ClosedTree) :
    Subject.Steps tree.term Term.identity := by
  induction tree with
  | identity => exact .refl _
  | app fn arg ihFn ihArg =>
    have toPair : Subject.Steps (.app fn.term arg.term)
        (.app Term.identity Term.identity) :=
      Subject.Steps.under_app ihFn ihArg
    exact toPair.trans (.cons (.beta (.var 0) Term.identity) (.refl _))

/-! The unbounded provider has no hidden type-specific behaviour: a closed
identity tree has exactly the same types as `I`.  The forward direction is
subject reduction to `I`; the reverse direction uses `I : T` to obtain
`I : T → T` at the proper type `T`, then applies the induction hypotheses to
the function and argument subtrees. -/
theorem closedTree_iff_identity_f1 (tree : ClosedTree) (T : Ty) :
    F1.HasType [] [] tree.term T ↔ F1.HasType [] [] Term.identity T := by
  induction tree generalizing T with
  | identity => exact Iff.rfl
  | app fn arg ihFn ihArg =>
    constructor
    · intro h
      exact SubjectPreservation.typing_steps h (by
        intro t ht
        cases ht) (closedTree_steps (.app fn arg))
    · intro h
      have kt : F1.HasKind [] T .star := F1.Boundary.typing_is_proper h
      have iTT : F1.HasType [] [] Term.identity (.arr T T) :=
        .inst F1.polymorphicIdentity kt
      have fnT : F1.HasType [] [] fn.term (.arr T T) := (ihFn (.arr T T)).mpr iTT
      have argT : F1.HasType [] [] arg.term T := (ihArg T).mpr h
      exact F1.HasType.app fnT argT

theorem closedTree_iff_identity_omega (tree : ClosedTree) (T : Ty) :
    HasType [] [] tree.term T ↔ HasType [] [] Term.identity T := by
  induction tree generalizing T with
  | identity => exact Iff.rfl
  | app fn arg ihFn ihArg =>
    constructor
    · intro h
      exact SpliceOmega.typing_steps h (by
        intro t ht
        cases ht) (closedTree_steps (.app fn arg))
    · intro h
      have kt : HasKind [] T .star := LocalKinding.proper h
      have iTT : HasType [] [] Term.identity (.arr T T) :=
        .inst Problem5.Omega.polymorphicIdentity kt
      have fnT : HasType [] [] fn.term (.arr T T) := (ihFn (.arr T T)).mpr iTT
      have argT : HasType [] [] arg.term T := (ihArg T).mpr h
      exact HasType.app fnT argT

/-! A computed open subject.  It is a beta-redex whose argument is the marked
declaration, so it is not the variable-only boundary in C066. -/
def openComputed : Term := .app (.lam (.var 0)) (.var 0)

private def openComputedTrace (d : List Kind) (out : List Ty)
    (fromU : out[0]? = some U) :
    Trace d out openComputed U := by
  exact .app (.lam (unit_kind d) (.var (i := 0) rfl (unit_kind d)))
    (.var fromU (unit_kind d))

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
  exact .inst_computed highConstantUKind (by decide) computedHighTargetKind
    computedHighAccepted (closedTreeTrace [] [] (.app .identity .identity))
    (closedTreeTrace_ok [] [] (.app .identity .identity))

private theorem empty_to_unit : AnchoredConsumer.CtxRel [] [U] := by
  intro i a look
  simp at look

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
source variable hidden inside a beta-redex.  Its ordinary target proof is
explicit, so the proof does not assume a target type for that high site. -/
private theorem openHighAdmissible :
    ComputedAdmissible (out := [U]) openHighTrace := by
  exact .inst_computed highConstantUKind (by decide) computedHighTargetKind
    computedHighAccepted (openComputedTrace [] [U] rfl) rfl

theorem computed_open_typable : F1.Typable openComputed := by
  exact typable openHighTrace openHighAdmissible p_to_unit_context unit_context_wf

end FrontierResearch.Lowering.ComputedInstances
