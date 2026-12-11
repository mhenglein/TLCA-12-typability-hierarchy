import FrontierResearch.Lowering.FreeOperand

namespace FrontierResearch.Lowering.HeadResultPath

open Problem5 Problem5.Omega Subject CriticalDemands

private abbrev bot := FreeHeadLowering.bottom

private theorem bot_kind_d (d : List Kind) : F1.HasKind d bot .star := .all (.var rfl)

private theorem bot_kind : F1.HasKind [] bot .star := bot_kind_d []

/-! Trace a result to a variable beyond the k nearest binders. Follow the
operator at an application or inspect the body at an immediate β-redex.
Reaching a substituted variable can require a separate analysis of the operand. -/

inductive FreePath : Nat → Term → Prop where
  | outer (le : k ≤ i) : FreePath k (.var i)
  | app (head : FreePath k f) : FreePath k (.app f a)
  | beta (body : FreePath (k + 1) b) : FreePath k (.app (.lam b) u)

private theorem subst_path (path : Steps m n) (s : Nat → Term) :
    Steps (subst s m) (subst s n) := by
  induction path with
  | refl => exact .refl _
  | cons step _ ih => exact .cons (TermCandidates.subst_step step s) ih

private theorem freeHead_inst (k : Nat) (m u : Term)
    (free : FreeHeadLowering.freeHead (k + 1) m = true) :
    FreeHeadLowering.freeHead k (Subject.inst m u) = true := by
  induction m generalizing k with
  | var i =>
    simp only [FreeHeadLowering.freeHead] at free ⊢
    cases i with
    | zero => simp at free
    | succ i =>
      have le : k + 1 ≤ i + 1 := of_decide_eq_true free
      have le' : k ≤ i := Nat.le_of_succ_le_succ le
      simpa [Subject.inst, Subject.subst, Subject.one,
        FreeHeadLowering.freeHead] using le'
  | lam b => simp [FreeHeadLowering.freeHead] at free
  | app f a ih _ =>
    apply ih (k := k)
    simpa [FreeHeadLowering.freeHead] using free

theorem FreePath.of_freeHead (free : FreeHeadLowering.freeHead k m = true) :
    FreePath k m := by
  induction m generalizing k with
  | var i =>
    exact .outer (of_decide_eq_true free)
  | lam b =>
    simp [FreeHeadLowering.freeHead] at free
  | app f a ih =>
    exact .app (ih (k := k) (by simpa [FreeHeadLowering.freeHead] using free))

/-- The syntactic trace actually computes an outer-variable head. -/
theorem FreePath.to_free (path : FreePath k m) :
    ∃ n, Steps m n ∧ FreeHeadLowering.freeHead k n = true := by
  induction path with
  | @outer k i le =>
    exact ⟨.var i, .refl _, by simp [FreeHeadLowering.freeHead, le]⟩
  | @app k f a head ih =>
    obtain ⟨n, path, free⟩ := ih
    exact ⟨.app n a, path.under_app (.refl _), by
      simpa [FreeHeadLowering.freeHead] using free⟩
  | @beta k b u body ih =>
    obtain ⟨n, path, free⟩ := ih
    refine ⟨Subject.inst n u, ?_, freeHead_inst k n u free⟩
    exact .cons (.beta b u) (by simpa [Subject.inst] using subst_path path (Subject.one u))

private theorem FreePath.retype_at
    (path : FreePath k m) (pre : List Ty) (eq : pre.length = k)
    (typed : F1.HasType d (pre ++ context n) m old)
    (target : F1.HasKind d t .star) :
    F1.HasType d (pre ++ context n) m t := by
  induction path generalizing pre d n old t with
  | @outer k i le =>
    have bound := SingleRedex.source_scope (F1.Embedding.hasType_embed typed)
    change i + 1 ≤ (pre ++ context n).length at bound
    have ge : pre.length ≤ i := eq ▸ le
    have slot : (pre ++ context n)[i]? = some bot := by
      rw [List.getElem?_append_right ge]
      simp only [List.length_append, context, List.length_replicate] at bound
      have inside : i - pre.length < n := by omega
      simp [context, inside, bot]
    exact .inst (.var slot (bot_kind_d d)) target
  | @app k f a head ih =>
    obtain ⟨dom, cod, hf, ha⟩ := SpliceFirst.app_parts typed rfl
    have hf' := ih (pre := pre) (eq := eq) (d := d) (n := n)
      (old := .arr dom cod) (t := .arr dom t) hf
      (.arr (F1.Boundary.typing_is_proper ha) target)
    exact .app hf' ha
  | @beta k b u body ih =>
    obtain ⟨dom, cod, hf, hu⟩ := SpliceFirst.app_parts typed rfl
    obtain ⟨a, c, hb, domain, _⟩ := F1Abstraction.arrow_view hf
    have hu' : F1.HasType d (pre ++ context n) u a :=
      .conv hu domain (F1.conv_wellKinded domain).2
    have hb' := ih (pre := a :: pre) (eq := by simp [eq]) (d := d) (n := n)
      (old := c) (t := t) hb target
    exact .app (.lam (F1.Boundary.typing_is_proper hu') hb') hu'

/-- Preserve the original local declarations and choose any proper result. -/
theorem FreePath.retype
    (path : FreePath pre.length m)
    (typed : F1.HasType d (pre ++ context n) m old)
    (target : F1.HasKind d t .star) :
    F1.HasType d (pre ++ context n) m t :=
  FreePath.retype_at path pre rfl typed target

/-- Apply the relative theorem with no local declarations. -/
theorem FreePath.at_bottom (path : FreePath 0 m) (typed : F1.Typable m) :
    FreeOperand.AtBottom m := by
  let n := SingleRedex.freeWidth m
  obtain ⟨t, h⟩ := CriticalHead.common_context (n := n) typed (Nat.le_refl _)
  exact ⟨n, FreePath.retype (pre := []) path h bot_kind⟩

/-- If the body is already headed by an outer variable, give the original
redex a bottom result while keeping its operand at the original domain. -/
theorem root_free_body (free : FreeHeadLowering.freeHead 1 b = true)
    (typed : F1.Typable (.app (.lam b) u)) :
    FreeOperand.AtBottom (.app (.lam b) u) := by
  exact FreePath.at_bottom (.beta (FreePath.of_freeHead free)) typed

end FrontierResearch.Lowering.HeadResultPath
