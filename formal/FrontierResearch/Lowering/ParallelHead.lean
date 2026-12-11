import FrontierResearch.Lowering.BottomObstruction

/-! A parallel round may contract any set of β-redexes already present,
including nested redexes. Track the head name without constructing copies of
the substituted term, then recover a typing of the original term. -/
namespace FrontierResearch.Lowering.ParallelHead

open Problem5 Problem5.Omega Subject SubjectPreservation CriticalDemands
open FreeOperand

/-- In the beta clause both children may develop before substitution. -/
inductive Round : Term → Term → Prop where
  | var : Round (.var i) (.var i)
  | lam : Round b b' → Round (.lam b) (.lam b')
  | app : Round f f' → Round u u' → Round (.app f u) (.app f' u')
  | beta : Round b b' → Round u u' → Round (.app (.lam b) u) (inst b' u')

theorem Round.refl (m : Term) : Round m m := by
  induction m with
  | var => exact .var
  | lam _ ih => exact .lam ih
  | app _ _ ihf ihu => exact .app ihf ihu

theorem Round.steps (r : Round m v) : Steps m v := by
  induction r with
  | var => exact .refl _
  | lam _ ih => exact ih.under_lam
  | app _ _ ihf ihu => exact ihf.under_app ihu
  | beta _ _ ihb ihu =>
    exact (ihb.under_lam.under_app ihu).trans (.cons (.beta _ _) (.refl _))

/-- The name at the head of a variable spine. A lambda in function
position needs another contraction before it can yield a name. -/
def headIndex : Term → Option Nat
  | .var i => some i
  | .lam _ => none
  | .app f _ => headIndex f

/-- A body headed by its parameter takes the head of its argument. An
outer name drops one de Bruijn level when the binder is removed. -/
def select : Option Nat → Option Nat → Option Nat
  | some 0, arg => arg
  | some (i+1), _ => some i
  | none, _ => none

private theorem head_inst (b u : Term) :
    headIndex (inst b u) = select (headIndex b) (headIndex u) := by
  induction b with
  | var i => cases i <;> rfl
  | lam => rfl
  | app _ _ ih _ => exact ih

/-- Compute the only free head a single parallel round can expose.
When the body selects the bound parameter, follow its actual operand. -/
def origin : Term → Option Nat
  | .var i => some i
  | .lam _ => none
  | .app (.lam b) u => select (origin b) (origin u)
  | .app f _ => origin f

private def full : Term → Term
  | .var i => .var i
  | .lam b => .lam (full b)
  | .app (.lam b) u => inst (full b) (full u)
  | .app f u => .app (full f) (full u)

private theorem full_round (m : Term) : Round m (full m) := by
  fun_induction full m <;> first
    | exact Round.var
    | solve | apply Round.lam <;> assumption
    | solve | apply Round.beta <;> assumption
    | solve | apply Round.app <;> assumption

private theorem head_full (m : Term) : headIndex (full m) = origin m := by
  fun_induction full m <;> simp_all [headIndex, origin, head_inst]

private theorem recognized (r : Round m v) (seen : headIndex v = some i) :
    origin m = some i := by
  induction r generalizing i with
  | var => exact seen
  | lam => cases seen
  | @app f f' u u' hf _ ih _ =>
    change headIndex f' = some i at seen
    cases f with
    | var | app => exact ih seen
    | lam => cases hf; cases seen
  | @beta b b' u u' _ _ ihb ihu =>
    rw [head_inst] at seen
    cases hb : headIndex b' with
    | none => simp [hb, select] at seen
    | some j =>
      cases j with
      | zero =>
        have hu := ihu (by simpa [hb,select] using seen)
        simp [origin, ihb hb, select, hu]
      | succ j =>
        simpa only [origin, ihb hb, select] using
          (show some j = some i by simpa [hb,select] using seen)

/-- Exact for all raw terms, whether or not they admit any typing. -/
theorem origin_iff : origin m = some i ↔ ∃ v, Round m v ∧ headIndex v = some i :=
  ⟨fun h => ⟨full m, full_round m, (head_full m).trans h⟩,
   fun ⟨_,r,h⟩ => recognized r h⟩

private abbrev bot := FreeHeadLowering.bottom
private theorem bot_kind : F1.HasKind d bot .star := .all (.var rfl)

theorem cons_wf (ka : F1.HasKind d a .star) (wf : WellFormed d g) :
    WellFormed d (a :: g) := by
  intro z hz
  rcases List.mem_cons.mp hz with rfl | hz
  · exact ka
  · exact wf _ hz

/-- Change one binder declaration while preserving the typings of all its
old uses. The new parameter must be able to supply the old declaration. -/
theorem replace_parameter (h : F1.HasType d (a :: g) b s)
    (ka : F1.HasKind d a .star) (wf : WellFormed d g)
    (use : F1.HasType d (p :: g) (.var 0) a) : F1.HasType d (p :: g) b s := by
  have sub : TypedSub d (a :: g) (p :: g) Term.var := by
    intro i z look
    cases i with
    | zero => cases look; exact use
    | succ i => exact .var look (wf _ (List.mem_of_getElem? (l := g) (i := i) look))
  have same := (VariableSpine.subst_vars b id).trans (rename_id b)
  exact same ▸ typing_subst h (cons_wf ka wf) sub

/-- Retype the original subject in its original context when the selected
head can take ∀X.X. Other free and locally bound declarations stay available. -/
theorem retype (r : Round m v) (seen : headIndex v = some i)
    (source : F1.HasType d g m s) (wf : WellFormed d g)
    (name : F1.HasType d g (.var i) bot) (target : F1.HasKind d t .star) :
    F1.HasType d g m t := by
  induction r generalizing i d g s t with
  | var =>
    cases seen
    exact .inst name target
  | lam => cases seen
  | app _ _ ih _ =>
    obtain ⟨a,_,f,u⟩ := SpliceFirst.app_parts source rfl
    exact .app (ih seen f wf name (.arr (F1.Boundary.typing_is_proper u) target)) u
  | @beta b b' u u' _ _ ihb ihu =>
    obtain ⟨_,_,f,arg⟩ := SpliceFirst.app_parts source rfl
    obtain ⟨p,_,body,domain,_⟩ := F1Abstraction.arrow_view f
    have kp := (F1.conv_wellKinded domain).2
    rw [head_inst] at seen
    cases hb : headIndex b' with
    | none => simp [hb,select] at seen
    | some j =>
      cases j with
      | zero =>
        have argBot := ihu (by simpa [hb,select] using seen) arg wf name bot_kind
        have bodyBot := replace_parameter body kp wf (.inst (.var rfl bot_kind) kp)
        exact .app (.lam bot_kind (ihb hb bodyBot (cons_wf bot_kind wf)
          (.var rfl bot_kind) target)) argBot
      | succ j =>
        have ji : j = i := by simpa [hb,select] using seen
        subst j
        have outer := ihb hb body (cons_wf kp wf) (typing_weaken_head name p) target
        exact .app (.lam kp outer) (.conv arg domain kp)

/-- All free names have the uniform bottom declaration. The original term
needs only some F₁ typing. The exposed free name may have any index. -/
theorem at_bottom (hit : origin m = some i) (h : F1.Typable m) : AtBottom m := by
  let n := max (SingleRedex.freeWidth m) (i+1)
  obtain ⟨v,r,seen⟩ := origin_iff.mp hit
  obtain ⟨_,src⟩ := CriticalHead.common_context (n := n) h (Nat.le_max_left ..)
  have lt : i < n := Nat.lt_of_succ_le (Nat.le_max_right ..)
  have look : (context n)[i]? = some bot := by simp [context, lt]
  exact ⟨n,retype r seen src (fun _ mem => (List.mem_replicate.mp mem).2 ▸ bot_kind)
    (.var look bot_kind) bot_kind⟩

/-- A genuine critical application for TLCA #12 cannot expose a free head
in one parallel round in either its operator or its operand. -/
theorem critical_children (c : CriticalHead.Critical (.app f u)) :
    origin f = none ∧ origin u = none := by
  have hf := c.smaller _ .function
  have hu := c.smaller _ .argument
  constructor
  · cases hit : origin f with
    | none => rfl
    | some i =>
      obtain ⟨n,h⟩ := FreeHeadStep.apply (at_bottom hit hf) hu
      exact (c.fails ⟨[],context n,bot,trivial,
        fun _ mem => (List.mem_replicate.mp mem).2 ▸ bot_kind, h⟩).elim
  · cases hit : origin u with
    | none => rfl
    | some i => exact (FreeOperand.critical_no_bottom c (at_bottom hit hu)).elim

theorem failure (h : BottomObstruction.Failure b u vs) :
    origin (Splice.apps (.app (.lam b) u) vs) = none := by
  cases hit : origin _ with
  | none => rfl
  | some i => exact (h.lacks_bottom (at_bottom hit h.original)).elim

end FrontierResearch.Lowering.ParallelHead
