import FrontierResearch.Lowering.FullProjectionCalls

/-! Keep full calls to K as literal applications while marking the remaining
uses of the head binder. The two operands of every full call remain visible. -/
namespace FrontierResearch.Lowering.ProjectionDemands
open Problem5 Problem5.Omega Subject SubjectPreservation
open CriticalDemands PolymorphicExpansion

/-- Replace only the head of (x a) b. Keep x and x a in every other position. -/
def residual : Nat → Term → Term
  | _, .var i => .var i
  | k, .lam b => .lam (residual (k + 1) b)
  | k, .app (.app (.var i) a) b =>
      if i = k then
        .app (.app Term.kestrel (residual k a)) (residual k b)
      else
        .app (.app (.var i) (residual k a)) (residual k b)
  | k, .app f a => .app (residual k f) (residual k a)

private abbrev At (p : Ty) (k : Nat) (m n : Term) : Prop :=
  ∀ {d g t}, WellFormed d g → g[k]? = some p →
    F1.HasType d g n t → F1.HasType d g m t

private theorem full_call (calls : FullProjectionCalls.Calls p)
    (left : At p k a a') (right : At p k b b') :
    At p k (.app (.app (.var k) a) b) (.app (.app Term.kestrel a') b') := by
  intro d g t wf look h
  have head := F1.HasType.var look (wf p (List.mem_of_getElem? look))
  have selected := SubjectPreservation.typing_steps h wf (SpliceOmega.selected_reduces_head a' b')
  obtain ⟨_, _, _, ignored⟩ := SpliceFirst.app_parts h rfl
  exact calls head (left wf look selected) (right wf look ignored)

private abbrev Children (p : Ty) (k : Nat) (m n : Term) : Prop :=
  match m, n with
  | .lam b, .lam v => At p (k + 1) b v
  | .app f a, .app h b => At p k f h ∧ At p k a b
  | _, _ => False

private theorem from_children (typed : F1.HasType d g n t)
    (stable : p.rename Nat.succ = p) :
    ∀ m, Children p k m n → WellFormed d g → g[k]? = some p →
      F1.HasType d g m t := by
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
    exact congrArg some stable
  | inst h hk ih => exact fun m rel wf look => .inst (ih m rel wf look) hk
  | conv h cv hk ih => exact fun m rel wf look => .conv (ih m rel wf look) cv hk

private theorem same (m : Term) : At p k m m := fun _ _ h => h

private theorem app_children (stable : p.rename Nat.succ = p)
    (left : At p k f f') (right : At p k u u') :
    At p k (.app f u) (.app f' u') := fun wf slot h =>
  from_children h stable _ ⟨left, right⟩ wf slot

private theorem rebuild (prod : F1.HasType [] [] Term.kestrel p)
    (calls : FullProjectionCalls.Calls p) (k : Nat) (b : Term) : At p k b (residual k b) := by
  have stable : p.rename Nat.succ = p := by
    rw [← ConversionNormal.substVarRename, Shared.closed_sub (F1.Boundary.typing_is_proper prod)]
  fun_induction residual k b with
  | case1 => exact same _
  | case2 _ _ sub => exact fun wf slot h => from_children h stable _ sub wf slot
  | case3 _ _ _ left right => exact full_call calls left right
  | case4 _ _ _ _ _ left right => exact app_children stable (app_children stable (same _) left) right
  | case5 _ _ _ _ left right => exact app_children stable left right

/-- A fixed declaration which handles all full calls can replace every
marked full head at the same result, through all implicit type operations. -/
theorem restore (prod : F1.HasType [] [] Term.kestrel p) (calls : FullProjectionCalls.Calls p)
    (wf : WellFormed d g) (slot : g[k]? = some p)
    (typed : F1.HasType d g (residual k b) t) : F1.HasType d g b t :=
  rebuild prod calls k b wf slot typed

end FrontierResearch.Lowering.ProjectionDemands
