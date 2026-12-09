import FrontierResearch.Lowering.NonErasingControl

/-! A projection guard makes every source constructor visibly use one shared
Kestrel declaration.  Applications use the guard twice around a closed
identity, while abstractions use it once on their body and once on the bound
variable.  Supplying Kestrel removes those calls and recovers the source. -/
namespace FrontierResearch.Lowering.ProjectionGuard

open Problem5 Problem5.Omega Subject FixedResultReduction SingleRedex NonErasingControl
open ObserverVariable

private abbrev idType : Ty := .all .star (.arr (.var 0) (.var 0))

/-- The projection guard.  `r` is the de Bruijn index of the shared
declaration, and `ren` maps source free variables into the current context. -/
def guard (r : Nat) (ren : Nat → Nat) : Term → Term
  | .var i => .var (ren i)
  | .lam b =>
      .lam (.app (.app (.var (r + 1)) (guard (r + 1) (upRen ren) b)) (.var 0))
  | .app f u =>
      .app (.app (.app (.var r) (guard r ren f)) Term.identity) (guard r ren u)

/-- The operator and its fixed K argument. -/
def operator (m : Term) : Term := .lam (guard 0 Nat.succ m)
def closedTest (m : Term) : Term := .app (operator m) K

/-- Count syntactically unused term binders. -/
def unusedBinders : Term → Nat
  | .var _ => 0
  | .lam body => (if uses 0 body then 0 else 1) + unusedBinders body
  | .app f u => unusedBinders f + unusedBinders u

private theorem redexes_nonlam (f u : Term) (h : ∀ b, f ≠ .lam b) :
    redexes (.app f u) = redexes f + redexes u := by
  cases f <;> simp [redexes] at *
  all_goals rfl

private theorem redexes_identity : redexes Term.identity = 0 := by
  simp only [Term.identity, redexes.eq_2, redexes.eq_1]

private theorem redexes_guard_lam (r : Nat) (ren : Nat → Nat) (b : Term) :
    redexes (.app (.app (.var r) (guard r ren b)) (.var 0)) =
      redexes (guard r ren b) := by
  rw [redexes_nonlam _ _ (by intro b; simp),
    redexes_nonlam _ _ (by intro b; simp)]
  simp only [redexes.eq_1, Nat.zero_add, Nat.add_zero]

private theorem redexes_guard_app (r : Nat) (ren : Nat → Nat)
    (f u : Term) :
    redexes (.app (.app (.app (.var r) (guard r ren f)) Term.identity)
      (guard r ren u)) = redexes (guard r ren f) + redexes (guard r ren u) := by
  rw [redexes_nonlam _ _ (by intro b; simp),
    redexes_nonlam _ _ (by intro b; simp),
    redexes_nonlam _ _ (by intro b; simp)]
  simp only [redexes.eq_1, redexes_identity, Nat.zero_add, Nat.add_zero]

theorem guard_normal (m : Term) (r : Nat) (ren : Nat → Nat) :
    redexes (guard r ren m) = 0 := by
  induction m generalizing r ren with
  | var => rfl
  | lam b ih =>
      change redexes (.app (.app (.var (r + 1))
        (guard (r + 1) (upRen ren) b)) (.var 0)) = 0
      rw [redexes_guard_lam]
      exact ih (r + 1) (upRen ren)
  | app f u ihf ihu =>
      change redexes (.app (.app (.app (.var r) (guard r ren f)) Term.identity)
        (guard r ren u)) = 0
      rw [redexes_guard_app, ihf r ren, ihu r ren]

theorem guard_nonErasing (m : Term) (r : Nat) (ren : Nat → Nat) :
    nonErasing (guard r ren m) = true := by
  induction m generalizing r ren with
  | var => rfl
  | lam b ih => simp [guard, nonErasing, uses, ih]
  | app f u ihf ihu =>
      simp [guard, nonErasing, uses, ihf, ihu, Term.identity]

theorem guard_unused (m : Term) (r : Nat) (ren : Nat → Nat) :
    unusedBinders (guard r ren m) = 0 := by
  induction m generalizing r ren with
  | var => rfl
  | lam b ih => simp [guard, unusedBinders, uses, ih]
  | app f u ihf ihu =>
      simp [guard, unusedBinders, ihf, ihu, Term.identity, uses]

private theorem guard_uses_app (f u : Term) (r : Nat) (ren : Nat → Nat) :
    uses r (guard r ren (.app f u)) = true := by
  simp [guard, uses]

theorem operator_nonErasing (f u : Term) :
    nonErasing (operator (.app f u)) = true := by
  simp [operator, nonErasing, guard_uses_app, guard_nonErasing]

theorem exact_unused (f u : Term) :
    unusedBinders (closedTest (.app f u)) = 1 := by
  simp [closedTest, operator, unusedBinders, guard_uses_app, guard_unused,
    Term.kestrel, uses]

theorem exact_one_redex (m : Term) :
    redexes (closedTest m) = 1 := by
  change 1 + redexes (guard 0 Nat.succ m) + redexes K = 1
  rw [guard_normal]
  simp only [Term.kestrel, redexes.eq_2, redexes.eq_1]

private theorem subst_rename_by (m : Term) (r : Nat → Nat) (s : Nat → Term)
    (hv : ∀ i, s (r i) = .var i) :
    Subject.subst s (Subject.rename r m) = m := by
  induction m generalizing r s with
  | var i => exact hv i
  | lam b ih =>
      simp only [Subject.rename, Subject.subst]
      apply congrArg Term.lam
      apply ih (r := upRen r) (s := Subject.lift s)
      intro i
      cases i with
      | zero => rfl
      | succ i => simp [Subject.lift, upRen, hv, Subject.rename]
  | app f u ihf ihu =>
      simp only [Subject.rename, Subject.subst]
      rw [ihf r s hv, ihu r s hv]

private theorem inst_rename (m u : Term) :
    Subject.inst (Subject.rename Nat.succ m) u = m := by
  exact subst_rename_by m Nat.succ (Subject.one u) (by
    intro i
    rfl)

private theorem projection_call (f u : Term) :
    Steps (.app (.app (.app K f) Term.identity) u) (.app f u) := by
  apply Steps.cons (.left (.left (.beta _ _)))
  have eq0 : Subject.inst (Term.lam (Term.var 1)) f =
      Term.lam (Subject.rename Nat.succ f) := by
    rfl
  rw [eq0]
  apply Steps.cons (.left (.beta _ _))
  rw [inst_rename]
  exact .refl _

private theorem projection_lambda (f x : Term) :
    Steps (.app (.app K f) x) f := by
  apply Steps.cons (.left (.beta _ _))
  have eq0 : Subject.inst (Term.lam (Term.var 1)) f =
      Term.lam (Subject.rename Nat.succ f) := by
    rfl
  rw [eq0]
  apply Steps.cons (.beta _ _)
  rw [inst_rename]
  exact .refl _

private theorem remove_projection (m : Term) (r : Nat) (ren out : Nat → Nat)
    (s : Nat → Term) (hr : s r = K)
    (hv : ∀ i, s (ren i) = .var (out i)) :
    Steps (Subject.subst s (guard r ren m)) (Subject.rename out m) := by
  induction m generalizing r ren out s with
  | var i =>
      simpa [guard, Subject.subst, Subject.rename, hv] using
        (Steps.refl (Term.var (out i)))
  | lam b ih =>
      apply Steps.under_lam
      simp only [guard, Subject.subst]
      have hshift : Subject.lift s (r + 1) = K := by
        simpa [Subject.lift, hr, Subject.rename, Term.kestrel, upRen]
      rw [hshift]
      have inner := projection_lambda
        (Subject.subst (Subject.lift s) (guard (r + 1) (upRen ren) b))
        (.var 0)
      exact inner.trans (ih (r := r + 1) (ren := upRen ren) (out := upRen out)
        (s := Subject.lift s) (by
          simpa [Subject.lift, hr, Subject.rename, Term.kestrel, upRen]) (by
          intro i
          cases i with
          | zero => rfl
          | succ i => simp [Subject.lift, upRen, hv, Subject.rename]))
  | app f u ihf ihu =>
      simp only [guard, Subject.subst, hr]
      exact (projection_call _ _).trans
        ((ihf r ren out s hr hv).under_app (ihu r ren out s hr hv))

theorem closedTest_reduces (m : Term) : Steps (closedTest m) m := by
  apply Steps.cons (.beta _ _)
  simpa [Subject.inst, Subject.rename_id] using
    remove_projection m 0 Nat.succ id (Subject.one K) rfl (fun _ => rfl)

private theorem cons_get_succ {α : Type} {x : α} {xs : List α}
    {i : Nat} {a : α} (h : xs[i]? = some a) :
    (x :: xs)[i + 1]? = some a := by
  simpa using h

private theorem id_kind : HasKind d idType .star :=
  .all (.arr (.var rfl) (.var rfl))

private theorem f1_id_kind : F1.HasKind d idType .star :=
  .all (.arr (.var rfl) (.var rfl))

private theorem identity_typing : HasType d g Term.identity idType :=
  .gen (.lam (.var rfl) (.var rfl (.var rfl)))

private theorem f1_identity_typing : F1.HasType d g Term.identity idType :=
  .gen (.lam (.var rfl) (.var rfl (.var rfl)))

private theorem f1_w_kind : F1.HasKind d W .star := by
  exact .all (.all (.arr (.var rfl) (.arr (.var rfl) (.var rfl))))

private theorem type_subst_rename_succ (t v : Ty) :
    (t.rename Nat.succ).subst (fun | 0 => v | n + 1 => .var n) = t := by
  rw [ConversionCore.tySR]
  have e : (fun i => ((fun | 0 => v | n + 1 => .var n) (Nat.succ i))) = Ty.var := by
    funext i
    rfl
  rw [e, ConversionCore.tyIdentity]

private theorem instantiate_W_body (x y : Ty) :
    instantiate (Ty.subst (liftSub (fun | 0 => x | n + 1 => .var n))
      (.arr (.var 1) (.arr (.var 0) (.var 1)))) y =
      .arr x (.arr y x) := by
  simp only [instantiate, Ty.subst, liftSub]
  exact congrArg (fun z => Ty.arr z (Ty.arr y z))
    (type_subst_rename_succ x y)

private theorem guard_typing (h : HasType d g m a) {ctx : List Ty}
    (r : Nat) (ren : Nat → Nat)
    (hr : ctx[r]? = some W)
    (env : ∀ {i t}, g[i]? = some t → ctx[ren i]? = some t) :
    HasType d ctx (guard r ren m) a := by
  induction h generalizing ctx r ren with
  | var look hk => exact .var (env look) hk
  | @lam d0 a0 g0 m0 b0 hk hb ih =>
      apply HasType.lam hk
      have body : HasType d0 (a0 :: ctx)
          (guard (r + 1) (upRen ren) m0) b0 :=
        ih (ctx := a0 :: ctx) (r := r + 1) (ren := upRen ren)
        (by exact cons_get_succ hr) (by
          intro i t look
          cases i with
          | zero => exact look
          | succ i =>
              have hi := env look
              simpa [upRen, Nat.succ_eq_add_one, Nat.add_assoc] using
                cons_get_succ (x := a0) hi)
      have shared : HasType d0 (a0 :: ctx) (.var (r + 1)) W :=
        .var (by exact cons_get_succ hr) (ProducersSyntax.omega_closed W_kind)
      have bkind : HasKind d0 b0 .star := LocalKinding.proper hb
      have first := HasType.inst (d := d0) shared bkind
      have second0 := HasType.inst first hk
      have second : HasType d0 (a0 :: ctx) (.var (r + 1))
          (.arr b0 (.arr a0 b0)) := by
        change HasType d0 (a0 :: ctx) (.var (r + 1))
          (instantiate (Ty.subst (liftSub (fun | 0 => b0 | n + 1 => .var n))
            (.arr (.var 1) (.arr (.var 0) (.var 1)))) a0) at second0
        rw [instantiate_W_body] at second0
        exact second0
      have bound : HasType d0 (a0 :: ctx) (.var 0) a0 := .var rfl hk
      exact .app (.app second body) bound
  | @app d0 g0 f0 a0 b0 u0 hf hu ihf ihu =>
      have fn := ihf r ren hr env
      have arg := ihu r ren hr env
      have shared : HasType d0 ctx (.var r) W :=
        .var hr (ProducersSyntax.omega_closed W_kind)
      have fkind : HasKind d0 (.arr a0 b0) .star := LocalKinding.proper hf
      have first := HasType.inst (d := d0) shared fkind
      have second0 := HasType.inst first id_kind
      have second : HasType d0 ctx (.var r)
          (.arr (.arr a0 b0) (.arr idType (.arr a0 b0))) := by
        change HasType d0 ctx (.var r)
          (instantiate (Ty.subst
            (liftSub (fun | 0 => .arr a0 b0 | n + 1 => .var n))
            (.arr (.var 1) (.arr (.var 0) (.var 1)))) idType) at second0
        rw [instantiate_W_body] at second0
        exact second0
      have applied := HasType.app
        (HasType.app (HasType.app second fn)
          (identity_typing (d := d0) (g := ctx))) arg
      exact applied
  | gen hb ih =>
      apply HasType.gen
      apply ih r ren (Finite.map_getElem? (Ty.rename Nat.succ) hr)
      intro i t look
      rw [List.getElem?_map] at look
      obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp look
      exact Finite.map_getElem? _ (env hv)
  | inst hb hk ih => exact .inst (ih r ren hr env) hk
  | conv hb cv hk ih => exact .conv (ih r ren hr env) cv hk

private theorem f1_guard_typing (h : F1.HasType d g m a) {ctx : List Ty}
    (r : Nat) (ren : Nat → Nat)
    (hr : ctx[r]? = some W)
    (env : ∀ {i t}, g[i]? = some t → ctx[ren i]? = some t) :
    F1.HasType d ctx (guard r ren m) a := by
  induction h generalizing ctx r ren with
  | var look hk => exact .var (env look) hk
  | @lam d0 a0 g0 m0 b0 hk hb ih =>
      apply F1.HasType.lam hk
      have body : F1.HasType d0 (a0 :: ctx)
          (guard (r + 1) (upRen ren) m0) b0 :=
        ih (ctx := a0 :: ctx) (r := r + 1) (ren := upRen ren)
        (by exact cons_get_succ hr) (by
          intro i t look
          cases i with
          | zero => exact look
          | succ i =>
              have hi := env look
              simpa [upRen, Nat.succ_eq_add_one, Nat.add_assoc] using
                cons_get_succ (x := a0) hi)
      have shared : F1.HasType d0 (a0 :: ctx) (.var (r + 1)) W :=
        .var (by exact cons_get_succ hr) f1_w_kind
      have bkind : F1.HasKind d0 b0 .star := F1.Boundary.typing_is_proper hb
      have first := F1.HasType.inst (d := d0) shared bkind
      have second0 := F1.HasType.inst first hk
      have second : F1.HasType d0 (a0 :: ctx) (.var (r + 1))
          (.arr b0 (.arr a0 b0)) := by
        change F1.HasType d0 (a0 :: ctx) (.var (r + 1))
          (instantiate (Ty.subst (liftSub (fun | 0 => b0 | n + 1 => .var n))
            (.arr (.var 1) (.arr (.var 0) (.var 1)))) a0) at second0
        rw [instantiate_W_body] at second0
        exact second0
      have bound : F1.HasType d0 (a0 :: ctx) (.var 0) a0 := .var rfl hk
      exact .app (.app second body) bound
  | @app d0 g0 f0 a0 b0 u0 hf hu ihf ihu =>
      have fn := ihf r ren hr env
      have arg := ihu r ren hr env
      have shared : F1.HasType d0 ctx (.var r) W := .var hr f1_w_kind
      have fkind : F1.HasKind d0 (.arr a0 b0) .star :=
        F1.Boundary.typing_is_proper hf
      have first := F1.HasType.inst (d := d0) shared fkind
      have second0 := F1.HasType.inst first f1_id_kind
      have second : F1.HasType d0 ctx (.var r)
          (.arr (.arr a0 b0) (.arr idType (.arr a0 b0))) := by
        change F1.HasType d0 ctx (.var r)
          (instantiate (Ty.subst
            (liftSub (fun | 0 => .arr a0 b0 | n + 1 => .var n))
            (.arr (.var 1) (.arr (.var 0) (.var 1)))) idType) at second0
        rw [instantiate_W_body] at second0
        exact second0
      have applied := F1.HasType.app
        (F1.HasType.app (F1.HasType.app second fn)
          (f1_identity_typing (d := d0) (g := ctx))) arg
      exact applied
  | gen hb ih =>
      apply F1.HasType.gen
      apply ih r ren (Finite.map_getElem? (Ty.rename Nat.succ) hr)
      intro i t look
      rw [List.getElem?_map] at look
      obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp look
      exact Finite.map_getElem? _ (env hv)
  | inst hb hk ih => exact .inst (ih r ren hr env) hk
  | conv hb cv hk ih => exact .conv (ih r ren hr env) cv hk

theorem operator_source (h : HasType d g m a) :
    HasType d g (operator m) (.arr W a) := by
  have body := guard_typing h 0 Nat.succ (ctx := W :: g) rfl
    (fun {_ _} look => look)
  have op : HasType d g (operator m) (.arr W a) :=
    .lam (ProducersSyntax.omega_closed W_kind) body
  exact op

theorem closedTest_source (h : HasType d g m a) :
    HasType d g (closedTest m) a := by
  have op := operator_source h
  have k : HasType d g K W :=
    .gen (.gen (.lam (.var rfl) (.lam (.var rfl)
      (.var (i := 1) rfl (.var rfl)))))
  exact .app op k

theorem operator_first (h : F1.HasType d g m a) :
    F1.HasType d g (operator m) (.arr W a) := by
  have body := f1_guard_typing h 0 Nat.succ (ctx := W :: g) rfl
    (fun {_ _} look => look)
  have op : F1.HasType d g (operator m) (.arr W a) := .lam f1_w_kind body
  exact op

theorem closedTest_first (h : F1.HasType d g m a) :
    F1.HasType d g (closedTest m) a := by
  have op := operator_first h
  have k : F1.HasType d g K W :=
    .gen (.gen (.lam (.var rfl) (.lam (.var rfl)
      (.var (i := 1) rfl (.var rfl)))))
  exact .app op k

theorem operator_closed (h : HasType [] [] m a) :
    freeWidth (operator m) = 0 := by
  exact Nat.eq_zero_of_le_zero (SingleRedex.source_scope (operator_source h))

theorem closedTest_closed (h : HasType [] [] m a) :
    freeWidth (closedTest m) = 0 := by
  simp [closedTest, freeWidth, Term.kestrel, operator_closed h]

/-- A reusable closed witness package.  The input may be any closed Fω
derivation; the output records the normal body, closed non-erasing operator,
exact raw counts, and the fixed W typing. -/
theorem wrapped_witness (h : HasType [] [] m a) :
    redexes (guard 0 Nat.succ (wrap m)) = 0 ∧
    freeWidth (operator (wrap m)) = 0 ∧
    nonErasing (operator (wrap m)) = true ∧
    redexes (closedTest (wrap m)) = 1 ∧
    unusedBinders (closedTest (wrap m)) = 1 ∧
    freeWidth (closedTest (wrap m)) = 0 ∧
    HasType [] [] (closedTest (wrap m)) W := by
  have hw : HasType [] [] (wrap m) W := wrap_W h
  exact ⟨guard_normal _ _ _, operator_closed hw,
    operator_nonErasing _ _, exact_one_redex _, exact_unused _ _,
    closedTest_closed hw, closedTest_source hw⟩

theorem closedTest_first_reflect (h : F1.Typable (closedTest m)) :
    F1.Typable m := by
  obtain ⟨d, g, a, hd, wf, ht⟩ := h
  exact ⟨d, g, a, hd, wf, SubjectPreservation.typing_steps ht wf
    (closedTest_reduces m)⟩

/-- The exact one-redex projection-guard test at the fixed Fω declaration W.
The result type on the target side is existentially chosen by `F1.Typable`.
The body is beta-normal, the operator is closed and non-erasing, and the
whole term has exactly one redex and one unused binder. -/
def ProjectionTest (r : Ty) : Prop :=
  ∀ body,
    redexes body = 0 →
    freeWidth (.lam body) = 0 →
    nonErasing (.lam body) = true →
    redexes (.app (.lam body) K) = 1 →
    unusedBinders (.app (.lam body) K) = 1 →
    HasType [] [] (.app (.lam body) K) r →
    F1.Typable (.app (.lam body) K)

private theorem projection_test_of_collapse
    (all : ∀ m, Omega.Typable m → F1.Typable m) :
    ProjectionTest W := by
  intro body _ _ _ _ _ typed
  exact all _ ⟨[], [], W, by simp, typed⟩

/-- The proposed one-unused-binder, one-redex closed test is equivalent to
global Fω-to-F₁ typability.  The reverse direction uses the wrapped closed
source from `close_open`; the projection guard then contracts back to it. -/
theorem collapse_iff_projection_W :
    (∀ m, Omega.Typable m → F1.Typable m) ↔ ProjectionTest W := by
  refine ⟨projection_test_of_collapse, ?_⟩
  intro test m hm
  obtain ⟨n, a, ha⟩ := FixedResultReduction.close_open hm
  let t := FixedResultReduction.wrap (FixedResultReduction.abstractTerm n m)
  have wt : HasType [] [] t W := by
    exact FixedResultReduction.wrap_W ha
  have op_closed : freeWidth (operator t) = 0 := by
    exact operator_closed wt
  have op_non_erasing : nonErasing (operator t) = true := by
    exact operator_nonErasing _ _
  have body_normal : redexes (guard 0 Nat.succ t) = 0 :=
    guard_normal _ _ _
  have target := test (guard 0 Nat.succ t) body_normal op_closed
    op_non_erasing (exact_one_redex t) (exact_unused _ _) (closedTest_source wt)
  have restored := closedTest_first_reflect target
  exact FixedResultReduction.extract_open (m := m) (n := n) (by
    simpa [t] using restored)

end FrontierResearch.Lowering.ProjectionGuard
