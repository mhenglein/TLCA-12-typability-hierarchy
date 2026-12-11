import FrontierResearch.Lowering.SmallestWitness

/-! Split an exact F₁ typing question at single-use contractions and closed
erasures. Each erased term is processed independently. A duplicating redex or
an erasure with an open operand remains a proof obligation. -/
namespace FrontierResearch.Lowering.SplitErasure
open Problem5 Problem5.Omega Subject FixedOperator SingleRedex
open LinearExpansion LinearNormal SubjectPreservation SmallestWitness

/-- A selected closed erasure, or a proof that none occurs anywhere. -/
inductive Search (m : Term) where
  | found (payload next : Term) (step : ErasingStep payload m next)
  | done (stop : ∀ v n, ¬ ErasingStep v m n)

private inductive Root (f u : Term) where
  | found (n : Term) (step : ErasingStep u (.app f u) n)
  | done (skip : ∀ b, f = .lam b → ¬ (occurrences 0 b = 0 ∧ freeWidth u = 0))

private def root (f u : Term) : Root f u :=
  match f with
  | .var _ | .app _ _ => .done (by intro _ eq; cases eq)
  | .lam b =>
    if h : occurrences 0 b = 0 ∧ freeWidth u = 0 then
      .found _ (.beta b h.1 h.2)
    else .done (by intro _ eq; cases eq; exact h)

def find : (m : Term) → Search m
  | .var _ => .done (by intro _ _ step; cases step)
  | .lam b =>
    match find b with
    | .found v n step => .found v (.lam n) (.lam step)
    | .done stop => .done (by intro _ _ step; cases step with | lam inner => exact stop _ _ inner)
  | .app f u =>
    match root f u with
    | .found n step => .found u n step
    | .done skip =>
      match find f with
      | .found v n step => .found v (.app n u) (.left step)
      | .done left =>
        match find u with
        | .found v n step => .found v (.app f n) (.right step)
        | .done right => .done (by
            intro _ _ step
            cases step with
            | beta b unused closed => exact skip b rfl ⟨unused,closed⟩
            | left inner => exact left _ _ inner
            | right inner => exact right _ _ inner)

structure Parts where
  subject : Term
  discarded : List Term
  deriving DecidableEq, Repr

private def join (live dead : Parts) : Parts :=
  ⟨live.subject, live.discarded ++ dead.subject :: dead.discarded⟩

def Stable (m : Term) := (∀ n, ¬ LinearStep m n) ∧ ∀ v n, ¬ ErasingStep v m n

structure Correct (m : Term) (p : Parts) : Prop where
  path : Steps m p.subject
  stable : ∀ z ∈ p.subject :: p.discarded, Stable z
  source : Omega.Typable m → ∀ z ∈ p.subject :: p.discarded, Omega.Typable z
  exact_typing : ∀ {d g t}, F1.FirstContext d → WellFormed d g →
    (F1.HasType d g m t ↔ F1.HasType d g p.subject t ∧ ∀ z ∈ p.discarded, F1.Typable z)

theorem Correct.typable (h : Correct m p) :
    F1.Typable m ↔ F1.Typable p.subject ∧ ∀ z ∈ p.discarded, F1.Typable z := by
  constructor
  · rintro ⟨d,g,t,ctx,wf,typed⟩
    obtain ⟨live,dead⟩ := (h.exact_typing ctx wf).mp typed
    exact ⟨⟨d,g,t,ctx,wf,live⟩,dead⟩
  · rintro ⟨⟨d,g,t,ctx,wf,live⟩,dead⟩
    exact ⟨d,g,t,ctx,wf,(h.exact_typing ctx wf).mpr ⟨live,dead⟩⟩

private theorem finish (m : Term) (stop : Stable m) : Correct m ⟨m,[]⟩ := by
  refine ⟨.refl _, ?_, ?_, ?_⟩
  · simpa using stop
  · simp
  · intro d g t _ _
    simp

private theorem linear (step : LinearStep m n) (next : Correct n p) : Correct m p where
  path := .cons (subject_step_of_linear step) next.path
  stable := next.stable
  source := by
    rintro ⟨d,g,t,wf,typed⟩
    exact next.source ⟨d,g,t,wf,SpliceOmega.typing_steps typed wf (.cons (subject_step_of_linear step) (.refl _))⟩
  exact_typing ctx wf := by
    rw [← next.exact_typing ctx wf]
    exact ⟨fun h => typing_step h wf (subject_step_of_linear step),
      fun h => PolymorphicExpansion.reverse_step step h wf⟩

private theorem join_forall (p : Term → Prop) (a b : Parts) :
    (∀ z ∈ (join a b).subject :: (join a b).discarded, p z) ↔
      (∀ z ∈ a.subject :: a.discarded, p z) ∧ (∀ z ∈ b.subject :: b.discarded, p z) := by
  simp only [join, List.forall_mem_cons, List.forall_mem_append, and_assoc]

private theorem erase (step : ErasingStep v m n) (live : Correct n a) (dead : Correct v b) :
    Correct m (join a b) where
  path := .cons (subject_step_of_erasing step) live.path
  stable := (join_forall ..).mpr ⟨live.stable,dead.stable⟩
  source typed := by
    obtain ⟨sn, sv⟩ := erasing_source_parts step typed
    exact (join_forall ..).mpr ⟨live.source sn,dead.source sv⟩
  exact_typing ctx wf := by
    simp only [join, List.forall_mem_append, List.forall_mem_cons]
    constructor
    · intro typed
      obtain ⟨l,rest⟩ := (live.exact_typing ctx wf).mp
        (typing_step typed wf (subject_step_of_erasing step))
      have payload := ((erasing_iff step).mp ⟨_,_,_,ctx,wf,typed⟩).2
      exact ⟨l,rest,dead.typable.mp payload⟩
    · rintro ⟨l,rest,allDead⟩
      have payload := FixedOperator.closed_first (dead.typable.mpr allDead) (erasing_operand_closed step)
      exact erasing_expansion step payload ((live.exact_typing ctx wf).mpr ⟨l,rest⟩) wf

/-- First contract a single-use redex if there is one. Otherwise split a
closed erasing redex into two strictly smaller questions. -/
private def compute (m : Term) : {p : Parts // Correct m p} :=
  match h : SingleUseReduction.next? m with
  | some n =>
    let a := compute n
    ⟨a.val, linear (SingleUseReduction.next_sound m h) a.property⟩
  | none =>
    match find m with
    | .done stop => ⟨⟨m,[]⟩, finish m ⟨(SingleUseReduction.next_none_iff m).mp h,stop⟩⟩
    | .found v n step =>
      let a := compute n
      let b := compute v
      ⟨join a.val b.val, erase step a.property b.property⟩
termination_by constructors m
decreasing_by
  · have smaller := SingleUseReduction.size_step (SingleUseReduction.next_sound m h); omega
  · exact erasing_step_size step
  · exact erasing_operand_size step

def split (m : Term) : Parts := (compute m).val

/-- Unfold one computation step to check explicit residuals in the kernel. -/
theorem split_step (m : Term) :
    split m = match SingleUseReduction.next? m with
      | some n => split n
      | none => match find m with
        | .done _ => ⟨m,[]⟩
        | .found v n _ => ⟨(split n).subject, (split n).discarded ++ (split v).subject :: (split v).discarded⟩ := by
  unfold split
  rw [compute]
  split <;> rename_i h <;> simp only [h]
  split <;> rfl

theorem correct (m : Term) : Correct m (split m) := (compute m).property

/-- The external typing stays fixed. Each discarded residual needs some
typing and can choose its own context independently of every other residual. -/
theorem exact_iff (ctx : F1.FirstContext d) (wf : WellFormed d g) :
    F1.HasType d g m t ↔ F1.HasType d g (split m).subject t ∧
      ∀ z ∈ (split m).discarded, F1.Typable z := (correct m).exact_typing ctx wf

def normalDiscarded (m : Term) : Bool := (split m).discarded.all (fun z => redexes z == 0)

theorem discharge (h : normalDiscarded m = true) : ∀ z ∈ (split m).discarded, F1.Typable z := by
  intro z hz
  exact normal_typable (eq_of_beq ((List.all_eq_true.mp h) z hz))

/-- At the polymorphic identity type, a normalized surviving expression must
be identity. All discarded code is checked in addition to this live result. -/
theorem identity (src : HasType [] [] m Rigid.unitTy) (normal : redexes (split m).subject = 0)
    (rest : normalDiscarded m = true) : F1.HasType [] [] m Rigid.unitTy := by
  have live := SpliceOmega.typing_steps src (by simp) (correct m).path
  have id := NormalProducer.normal_at_identity live normal
  apply (exact_iff (d := []) (g := []) trivial (by intro t mem; cases mem)).mpr
  exact ⟨id ▸ F1.polymorphicIdentity,discharge rest⟩

end FrontierResearch.Lowering.SplitErasure
