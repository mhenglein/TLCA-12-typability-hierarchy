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

private theorem restored (cov : Covered s k b) : At s k b (subst (fill s k) b) := by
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
    have call : F1.HasType d g (.app Term.identity (subst (fill .identity k) a)) t := by
      simpa [subst, fill, Supplier.term] using h
    have arg := ih wf look (typing_step call wf (.beta _ _))
    have var : F1.HasType d g (.var k) Rigid.unitTy := .var look (.all (.arr (.var rfl) (.var rfl)))
    exact .app (.inst var (F1.Boundary.typing_is_proper arg)) arg
  | @kCall k a b _ _ iha ihb =>
    intro d g t wf look h
    have call : F1.HasType d g (.app (.app Term.kestrel (subst (fill .kestrel k) a))
        (subst (fill .kestrel k) b)) t := by simpa [subst, fill, Supplier.term] using h
    have arg := iha wf look (typing_steps call wf (SpliceOmega.selected_reduces_head _ _))
    obtain ⟨y, _, _, discard⟩ := SpliceFirst.app_parts call rfl
    have other := ihb wf look discard
    have op : F1.HasType d g (.var k) ObserverVariable.W := .var look
      (.all (.all (.arr (.var rfl) (.arr (.var rfl) (.var rfl)))))
    have both := F1.HasType.inst (.inst op (F1.Boundary.typing_is_proper arg))
      (F1.Boundary.typing_is_proper other)
    have atCall : F1.HasType d g (.var k) (.arr t (.arr y t)) := by
      simpa [ObserverVariable.W, instantiate, Ty.subst, liftSub, tySR, tyRS, tyIdentity] using both
    exact .app (.app atCall arg) other

/-- Use the usual single polymorphic declaration for the supplier. Every
typing of the reduct is restored in the same context at the same type. -/
theorem restore (cov : Covered s 0 b) : Restores (.app (.lam b) s.term) (inst b s.term) := by
  intro d g t wf h
  have arg : F1.HasType d g s.term s.scheme := supplies s
  have kind := F1.Boundary.typing_is_proper arg
  have body := typing_weaken_head h s.scheme
  rw [fill_zero] at body
  exact .app (.lam kind (restored cov (well_cons kind wf) rfl body)) arg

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

end FrontierResearch.Lowering.SaturatedCalls
