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
abbrev OrdinaryProvider (m : Term) : Prop :=
  ∀ {d : List Kind} {out : List Ty},
    ∃ tr : Trace d out m U, firstOnly tr = true

/-! Replace the leaf variable in an ordinary lookup trace by an arbitrary
ordinary proof of `m : U`.  The provider is queried at the exact kind and term
contexts created by each enclosing generalisation. -/
private theorem splice_aux
    {d : List Kind} {out : List Ty} {z : Nat} {m : Term} {s : Term} {t : Ty}
    (ordinary : OrdinaryProvider m)
    (lookup : Trace d out s t) (hs : s = .var z)
    (lookup_ok : firstOnly lookup = true)
    (fromU : out[z]? = some U) :
    ∃ result : Trace d out m t, firstOnly result = true := by
  induction lookup generalizing z with
  | var look hk =>
    cases hs
    obtain rfl := Option.some.inj (look.symm.trans fromU)
    exact ordinary
  | lam hk body ih =>
    cases hs
  | app fn arg ihFn ihArg =>
    cases hs
  | @gen k d m' b g body ih =>
    have mapped : (List.map (Ty.rename Nat.succ) g)[z]? = some U := by
      rw [List.getElem?_map]
      exact Option.map_eq_some_iff.mpr ⟨U, fromU, by rfl⟩
    obtain ⟨result, good⟩ := ih hs
      (by simpa [firstOnly] using lookup_ok) mapped
    exact ⟨.gen result, good⟩
  | inst body ha ih =>
    have pieces := Bool.and_eq_true_iff.mp lookup_ok
    obtain ⟨result, good⟩ := ih hs pieces.1 fromU
    exact ⟨.inst result ha, by simp [firstOnly, good, pieces.2]⟩
  | conv body cv hk ih =>
    obtain ⟨result, good⟩ := ih hs
      (by simpa [firstOnly] using lookup_ok) fromU
    exact ⟨.conv result cv hk, good⟩

private theorem splice_lookup
    {d : List Kind} {out : List Ty} {z : Nat} {m : Term} {t : Ty}
    (ordinary : OrdinaryProvider m)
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
      (ordinary : OrdinaryProvider m) :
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

end FrontierResearch.Lowering.ComputedInstances
