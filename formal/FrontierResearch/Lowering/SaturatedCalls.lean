import FrontierResearch.Lowering.CriticalHead

/-! Reverse a head contraction when each use of the bound identity or first
projection supplies all the arguments needed to select its result. -/
namespace FrontierResearch.Lowering.SaturatedCalls

open Problem5 Problem5.Omega Subject SubjectPreservation PolymorphicExpansion
open ConversionCore

inductive Supplier where
  | identity
  | kestrel

def Supplier.term : Supplier → Term
  | .identity => Term.identity
  | .kestrel => Term.kestrel

def Supplier.scheme : Supplier → Ty
  | .identity => Rigid.unitTy
  | .kestrel => ObserverVariable.W

private theorem supplies (s : Supplier) : F1.HasType d g s.term s.scheme := by
  cases s with
  | identity => exact .gen (.lam (.var rfl) (.var rfl (.var rfl)))
  | kestrel => exact .gen (.gen (.lam (.var rfl) (.lam (.var rfl) (.var rfl (.var rfl)))))

/-- Every occurrence of the marked variable is the head of a call with enough
arguments. Other applications and lambdas place no further restriction. -/
inductive Covered : Supplier → Nat → Term → Prop where
  | other : i ≠ k → Covered s k (.var i)
  | lam : Covered s (k+1) b → Covered s k (.lam b)
  | app : Covered s k f → Covered s k a → Covered s k (.app f a)
  | idCall : Covered .identity k a → Covered .identity k (.app (.var k) a)
  | kCall : Covered .kestrel k a → Covered .kestrel k b →
      Covered .kestrel k (.app (.app (.var k) a) b)

/-- Test whether each occurrence of the marked variable heads a call with
at least one argument. A variable in function position already satisfies this test. -/
def allApplied (k : Nat) : Term → Bool
  | .var i => i != k
  | .lam b => allApplied (k+1) b
  | .app f v => (match f with | .var _ => true | _ => allApplied k f) && allApplied k v

theorem Covered.allApplied_eq (h : Covered s k b) : allApplied k b = true := by
  induction h with
  | other ne => simpa [allApplied] using ne
  | lam _ ih => exact ih
  | @app s k f v _ _ ihf ihv => cases f <;> simp_all [allApplied]
  | idCall _ ih => simpa [allApplied] using ih
  | kCall _ _ iha ihb => simp [allApplied,iha,ihb]

/-- The one-argument grammar recognizes exactly the successful raw tests. -/
theorem allApplied_iff (b : Term) (k : Nat) : allApplied k b = true ↔ Covered .identity k b := by
  refine ⟨?_, Covered.allApplied_eq⟩
  induction b generalizing k with
  | var i => intro h; exact .other (by simpa [allApplied] using h)
  | lam b ih => intro h; exact .lam (ih _ h)
  | app f v ihf ihv =>
    intro h
    cases f with
    | var i =>
      have arg := ihv k (by simpa [allApplied] using h)
      by_cases eq : i = k
      · subst i; exact .idCall arg
      · exact .app (.other eq) arg
    | lam b =>
      obtain ⟨hf, hv⟩ := Bool.and_eq_true_iff.mp h
      exact .app (ihf k hf) (ihv k hv)
    | app f w =>
      obtain ⟨hf, hv⟩ := Bool.and_eq_true_iff.mp h
      exact .app (ihf k hf) (ihv k hv)


private def fill (s : Supplier) (k i : Nat) : Term :=
  if i = k then s.term else .var i

private theorem fill_lift (s : Supplier) (k : Nat) : lift (fill s k) = fill s (k+1) := by
  funext i
  cases i with
  | zero => rfl
  | succ i => by_cases h : i = k <;> cases s <;> simp [lift, fill, h, Supplier.term] <;> rfl

private theorem fill_zero (s : Supplier) (b : Term) :
    rename Nat.succ (inst b s.term) = subst (fill s 0) b := by
  rw [inst, TermCandidates.rename_subst]
  congr 1
  funext i
  cases i <;> cases s <;> rfl

private abbrev At (s : Supplier) (k : Nat) (m n : Term) : Prop :=
  ∀ {d g t}, WellFormed d g → g[k]? = some s.scheme →
    F1.HasType d g n t → F1.HasType d g m t

private def Children (s : Supplier) (k : Nat) : Term → Term → Prop
  | .lam b, .lam v => At s (k+1) b v
  | .app f a, .app h b => At s k f h ∧ At s k a b
  | _, _ => False

private theorem children_at (typed : F1.HasType d g n t) :
    ∀ m, Children s k m n → WellFormed d g → g[k]? = some s.scheme → F1.HasType d g m t := by
  induction typed with
  | var => intro m rel; cases m <;> exact False.elim rel
  | lam hk hb _ =>
    intro m rel wf look
    cases m with
    | lam b => exact .lam hk (rel (well_cons hk wf) look hb)
    | var | app => exact False.elim rel
  | app hf hu _ _ =>
    intro m rel wf look
    cases m with
    | app f u => exact .app (rel.1 wf look hf) (rel.2 wf look hu)
    | var | lam => exact False.elim rel
  | gen h ih =>
    intro m rel wf look
    apply F1.HasType.gen (ih m rel (well_shift wf _) ?_)
    rw [List.getElem?_map, look]
    cases s <;> rfl
  | inst h hk ih => exact fun m rel wf look => .inst (ih m rel wf look) hk
  | conv h cv hk ih => exact fun m rel wf look => .conv (ih m rel wf look) cv hk

private theorem projection_lambda (typed : F1.HasType d g m t) :
    ∀ v, m = .lam (rename Nat.succ v) → g[k]? = some ObserverVariable.W →
      F1.HasType d g (.app (.var k) v) t := by
  induction typed with
  | var | app => intro v eq; cases eq
  | @lam d a g m t hk body _ =>
    intro v eq look
    cases eq
    have chosen := drop_head body
    have op : F1.HasType d g (.var k) ObserverVariable.W := .var look
      (.all (.all (.arr (.var rfl) (.arr (.var rfl) (.var rfl)))))
    have specialized := F1.HasType.inst (.inst op (F1.Boundary.typing_is_proper chosen)) hk
    have asArrow : F1.HasType d g (.var k) (.arr t (.arr a t)) := by
      simpa [ObserverVariable.W, instantiate, Ty.subst, liftSub, tySR, tyRS, tyIdentity] using specialized
    exact .app asArrow chosen
  | gen _ ih =>
    intro v eq look
    apply F1.HasType.gen (ih v eq ?_)
    rw [List.getElem?_map, look]
    rfl
  | inst _ hk ih => exact fun v eq look => .inst (ih v eq look) hk
  | conv _ cv hk ih => exact fun v eq look => .conv (ih v eq look) cv hk

/-- The first argument alone fixes the value returned by a partially applied K.
The result t may still be polymorphic. -/
theorem projection_call (wf : WellFormed d g) (look : g[k]? = some ObserverVariable.W)
    (h : F1.HasType d g (.app Term.kestrel v) t) : F1.HasType d g (.app (.var k) v) t :=
  projection_lambda (typing_step h wf (.beta _ _)) v rfl look


private theorem call_at (s : Supplier) (arg : At s k a v) :
    At s k (.app (.var k) a) (.app s.term v) := by
  intro d g t wf look h
  have lookupCall : F1.HasType d g (.app (.var k) v) t := by
    cases s with
    | identity =>
      have val : F1.HasType d g v t := typing_step h wf (.beta _ _)
      have op : F1.HasType d g (.var k) Rigid.unitTy := .var look (.all (.arr (.var rfl) (.var rfl)))
      exact .app (.inst op (F1.Boundary.typing_is_proper val)) val
    | kestrel => exact projection_call wf look h
  exact children_at (s := s) (k := k) lookupCall _ ⟨fun _ _ typed => typed, arg⟩ wf look

private theorem restored (cov : Covered mode k b) (s : Supplier) : At s k b (subst (fill s k) b) := by
  induction cov with
  | other ne => intro d g t wf look h; simpa [subst, fill, ne] using h
  | lam cov ih =>
    intro d g t wf look h
    simp only [subst, fill_lift] at h
    exact children_at h _ ih wf look
  | app _ _ ihf ihu =>
    intro d g t wf look h
    exact children_at h _ ⟨ihf, ihu⟩ wf look
  | @idCall k a _ ih =>
    intro d g t wf look h
    apply call_at s ih wf look
    simpa [subst, fill] using h
  | @kCall k a b _ _ iha ihb =>
    intro d g t wf look h
    have call : F1.HasType d g (.app (.app s.term (subst (fill s k) a)) (subst (fill s k) b)) t := by
      simpa [subst, fill] using h
    exact children_at call _ ⟨call_at s iha, ihb⟩ wf look


private theorem restore_with (cov : Covered mode 0 b) (s : Supplier) :
    Restores (.app (.lam b) s.term) (inst b s.term) := by
  intro d g t wf h
  have arg : F1.HasType d g s.term s.scheme := supplies s
  have kind := F1.Boundary.typing_is_proper arg
  have body := typing_weaken_head h s.scheme
  rw [fill_zero] at body
  exact .app (.lam kind (restored cov s (well_cons kind wf) rfl body)) arg

/-- Restore every fully applied use of the original supplier at the same type. -/
theorem restore (cov : Covered s 0 b) : Restores (.app (.lam b) s.term) (inst b s.term) :=
  restore_with cov s


private theorem spine (h : Restores m n) (vs : List Term) :
    Restores (Splice.apps m vs) (Splice.apps n vs) := by
  induction vs generalizing m n with
  | nil => exact h
  | cons v vs ih => exact ih h.left

/-- Additional arguments, open terms and implicit type rules preserve the exact equivalence. -/
theorem exact_iff (cov : Covered s 0 b) (wf : WellFormed d g) :
    F1.HasType d g (Splice.apps (.app (.lam b) s.term) vs) t ↔
      F1.HasType d g (Splice.apps (inst b s.term) vs) t :=
  ⟨fun h => typing_step h wf (CriticalHead.beta_spine (.beta _ _) vs), spine (restore cov) vs wf⟩

/-- A critical supplier equal to I or K must have an occurrence with too few arguments. -/
theorem never_critical (cov : Covered s 0 b) (vs : List Term) :
    ¬ CriticalHead.Critical (Splice.apps (.app (.lam b) s.term) vs) := by
  intro h
  obtain ⟨d,g,t,ctx,wf,typed⟩ := h.smaller _ (.step (CriticalHead.beta_spine (.beta _ _) vs))
  exact h.fails ⟨d,g,t,ctx,wf,(exact_iff cov wf).mpr typed⟩

/-- A single argument to I or K suffices at every occurrence, with any trailing spine. -/
theorem one_argument_iff (s : Supplier) (called : allApplied 0 b = true) (wf : WellFormed d g) :
    F1.HasType d g (Splice.apps (.app (.lam b) s.term) vs) t ↔
      F1.HasType d g (Splice.apps (inst b s.term) vs) t :=
  ⟨fun h => typing_step h wf (CriticalHead.beta_spine (.beta _ _) vs),
    spine (restore_with ((allApplied_iff b 0).mp called) s) vs wf⟩

/-- Any critical head on I or K has a use that receives no argument. -/
theorem critical_has_bare_use (s : Supplier) (h : CriticalHead.Critical (Splice.apps (.app (.lam b) s.term) vs)) :
    allApplied 0 b = false := by
  cases eq : allApplied 0 b with
  | false => rfl
  | true =>
    obtain ⟨d,g,t,ctx,wf,typed⟩ := h.smaller _ (.step (CriticalHead.beta_spine (.beta _ _) vs))
    exact (h.fails ⟨d,g,t,ctx,wf,(one_argument_iff s eq wf).mpr typed⟩).elim


namespace Mixed

private abbrev bot := FreeHeadLowering.bottom

/-- A bare occurrence may be an immediate argument of a spine whose head
is free outside the distinguished binder. Calls on the marked variable can be nested. -/
inductive Covered : Nat → Term → Prop where
  | other : i ≠ k → Covered k (.var i)
  | lam : Covered (k+1) b → Covered k (.lam b)
  | app : Covered k f → Covered k a → Covered k (.app f a)
  | call : Covered k a → Covered k (.app (.var k) a)
  | pass : Covered k f → FreeHeadLowering.freeHead (k+1) f = true → Covered k (.app f (.var k))

/-- Decide coverage from the raw term and the binder depth. -/
def check (k : Nat) : Term → Bool
  | .var i => i != k
  | .lam b => check (k+1) b
  | .app f a =>
      (decide (f = .var k) && check k a) ||
      (check k f && (check k a || (FreeHeadLowering.freeHead (k+1) f && decide (a = .var k))))

theorem check_iff (k : Nat) (b : Term) : check k b = true ↔ Covered k b := by
  constructor
  · induction b generalizing k with
    | var i => intro h; exact .other (by simpa [check] using h)
    | lam b ih => intro h; exact .lam (ih _ h)
    | app f a ihf iha =>
      simp only [check, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
      rintro (⟨rfl,ha⟩ | ⟨hf,ha | ⟨free,rfl⟩⟩)
      · exact .call (iha _ ha)
      · exact .app (ihf _ hf) (iha _ ha)
      · exact .pass (ihf _ hf) free
  · intro c
    induction c with
    | other ne => simpa [check] using ne
    | lam _ ih => exact ih
    | app _ _ ihf iha => simp [check,ihf,iha]
    | call _ ih => simp [check,ih]
    | pass _ free ih => simp [check,free,ih]


private abbrev Outer (k : Nat) (g : List Ty) : Prop :=
  ∀ {i p}, k < i → g[i]? = some p → p = bot

private theorem outer_lam (tail : Outer k g) (a : Ty) : Outer (k+1) (a :: g) := by
  intro i p gt look
  cases i with
  | zero => omega
  | succ i => exact tail (by omega : k < i) look

private theorem outer_shift (tail : Outer k g) : Outer k (g.map (Ty.rename Nat.succ)) := by
  intro i p gt look
  rw [List.getElem?_map] at look
  obtain ⟨a,ha,rfl⟩ := Option.map_eq_some_iff.mp look
  rw [tail gt ha]
  rfl

/-- Rechoose the result of a free head, keeping all of its arguments in place. -/
private theorem flexible (f : Term) (free : FreeHeadLowering.freeHead (k+1) f = true)
    (typed : F1.HasType d g f p) (tail : Outer k g) (kt : F1.HasKind d t .star) : F1.HasType d g f t := by
  induction f generalizing p t with
  | var i =>
    have gt : k < i := of_decide_eq_true free
    have bound : i < g.length := SingleRedex.source_scope (F1.Embedding.hasType_embed typed)
    have slot := List.getElem?_eq_getElem bound
    have look : g[i]? = some bot := slot.trans (congrArg some (tail gt slot))
    exact .inst (.var look (.all (.var rfl))) kt
  | app f a ih _ =>
    obtain ⟨_,_,hf,ha⟩ := SpliceFirst.app_parts typed rfl
    exact .app (ih free hf (.arr (F1.Boundary.typing_is_proper ha) kt)) ha
  | lam b => cases free

private abbrev Changes (s : Supplier) (k : Nat) (m n : Term) : Prop :=
  ∀ {d g t}, WellFormed d g → g[k]? = some s.scheme → Outer k g →
    F1.HasType d g n t → F1.HasType d g m t

private def Children (s : Supplier) (k : Nat) : Term → Term → Prop
  | .lam b, .lam v => Changes s (k+1) b v
  | .app f a, .app h b => Changes s k f h ∧ Changes s k a b
  | _, _ => False

private theorem from_children (typed : F1.HasType d g n t) :
    ∀ m, Children s k m n → WellFormed d g → g[k]? = some s.scheme → Outer k g → F1.HasType d g m t := by
  induction typed with
  | var => intro m rel; cases m <;> exact False.elim rel
  | lam hk hb _ =>
    intro m rel wf look tail
    cases m with
    | lam b => exact .lam hk (rel (well_cons hk wf) look (outer_lam tail _) hb)
    | var | app => exact False.elim rel
  | app hf hu _ _ =>
    intro m rel wf look tail
    cases m with
    | app f u => exact .app (rel.1 wf look tail hf) (rel.2 wf look tail hu)
    | var | lam => exact False.elim rel
  | gen _ ih =>
    intro m rel wf look tail
    apply F1.HasType.gen (ih m rel (well_shift wf _) ?_ (outer_shift tail))
    rw [List.getElem?_map,look]
    cases s <;> rfl
  | inst _ hk ih => exact fun m rel wf look tail => .inst (ih m rel wf look tail) hk
  | conv _ cv hk ih => exact fun m rel wf look tail => .conv (ih m rel wf look tail) cv hk

private theorem rebuild (s : Supplier) (covers : Covered k b) : Changes s k b (subst (fill s k) b) := by
  induction covers with
  | other ne => intro d g t wf slot tail h; simpa [subst,fill,ne] using h
  | lam _ ih =>
    intro d g t wf slot tail h
    simp only [subst,fill_lift] at h
    exact from_children h _ ih wf slot tail
  | app _ _ ihf iha =>
    intro d g t wf slot tail h
    exact from_children h _ ⟨ihf,iha⟩ wf slot tail
  | @call k a _ ih =>
    intro d g t wf slot tail h
    have direct : F1.HasType d g (.app s.term (subst (fill s k) a)) t := by simpa [subst,fill] using h
    have converted := call_at s (k := k) (a := subst (fill s k) a) (fun _ _ h => h) wf slot direct
    exact from_children converted _ ⟨fun _ _ _ h => h,ih⟩ wf slot tail
  | @pass k f _ free ih =>
    intro d g t wf slot tail h
    obtain ⟨_,_,typed,_⟩ := SpliceFirst.app_parts h rfl
    have fn := ih wf slot tail typed
    have scheme := F1.Boundary.typing_is_proper (supplies (d := d) (g := g) s)
    have arg : F1.HasType d g (.var _) s.scheme := .var slot scheme
    exact .app (flexible f free fn tail (.arr scheme (F1.Boundary.typing_is_proper h))) arg

private theorem restore_root (s : Supplier) (covers : Covered 0 b)
    (h : F1.HasType d (List.replicate n bot) (inst b s.term) t) :
    F1.HasType d (List.replicate n bot) (.app (.lam b) s.term) t := by
  have arg : F1.HasType d (List.replicate n bot) s.term s.scheme := supplies s
  have karg := F1.Boundary.typing_is_proper arg
  have wf : WellFormed d (List.replicate n bot) := by
    intro a ha
    rw [(List.mem_replicate.mp ha).2]
    exact .all (.var rfl)
  have shifted := typing_weaken_head h s.scheme
  rw [fill_zero] at shifted
  have tail : Outer 0 (s.scheme :: List.replicate n bot) := by
    intro i p gt slot
    cases i with
    | zero => omega
    | succ i => exact (List.mem_replicate.mp (List.mem_of_getElem? (show (List.replicate n bot)[i]? = some p from slot))).2
  exact .app (.lam karg (rebuild s covers (well_cons karg wf) rfl tail shifted)) arg

/-- Every F₁ typing in the standard free context survives, including outer type
rules and arbitrary trailing arguments. -/
theorem exact_iff (s : Supplier) (covers : Covered 0 b) :
    F1.HasType d (List.replicate n FreeHeadLowering.bottom) (Splice.apps (.app (.lam b) s.term) vs) t ↔
      F1.HasType d (List.replicate n FreeHeadLowering.bottom) (Splice.apps (inst b s.term) vs) t := by
  constructor
  · intro h
    apply typing_step h _ (CriticalHead.beta_spine (.beta _ _) vs)
    intro a ha
    rw [(List.mem_replicate.mp ha).2]
    exact .all (.var rfl)
  · exact CriticalHead.restore_spine vs (fun h => restore_root s covers h)

/-- Critical heads must have a bare occurrence outside direct arguments of free heads. -/
theorem never_critical (s : Supplier) (covers : Covered 0 b) (vs : List Term) :
    ¬ CriticalHead.Critical (Splice.apps (.app (.lam b) s.term) vs) := by
  intro c
  have good := c.smaller _ (.step (CriticalHead.beta_spine (.beta _ _) vs))
  obtain ⟨_,typed⟩ := CriticalHead.common_context good (Nat.le_refl _)
  apply c.fails ⟨[],_,_,trivial,_,(exact_iff s covers).mpr typed⟩
  intro a ha
  rw [(List.mem_replicate.mp ha).2]
  exact .all (.var rfl)

end Mixed


end FrontierResearch.Lowering.SaturatedCalls
