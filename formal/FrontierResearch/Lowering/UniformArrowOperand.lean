import FrontierResearch.Lowering.FreeOperand

/-! A single declaration supplies every type obtainable by a lambda. When a
computed operand itself admits that declaration, it can meet all requests
made of its copies under a head β-contraction. -/
namespace FrontierResearch.Lowering.UniformArrowOperand
open Problem5 Problem5.Omega Subject CriticalDemands SubjectPreservation

/-- The domain and codomain can be chosen independently at every use. -/
def scheme : Ty := .all .star (.all .star (.arr (.var 1) (.var 0)))

private theorem proper : F1.HasKind d scheme .star :=
  .all (.all (.arr (.var rfl) (.var rfl)))

/-- A term with this scheme supplies any proper arrow in its current context. -/
theorem specialize (h : F1.HasType d g m scheme) (ka : F1.HasKind d a .star)
    (kb : F1.HasKind d b .star) : F1.HasType d g m (.arr a b) := by
  have both := F1.HasType.inst (F1.HasType.inst h ka) kb
  change F1.HasType d g m (.arr (instantiate (a.rename Nat.succ) b) b) at both
  have drop : instantiate (a.rename Nat.succ) b = a := StateTransition.drop_rename a b
  simpa only [drop] using both

/-- Follow an actual lambda derivation. At its term-introduction rule,
instantiate the two variables with the domain and result found there.
All surrounding type rules can be repeated on the lookup. -/
private theorem lookup_of_lambda (h : F1.HasType d g m t) (isLam : ∃ b, m = .lam b) :
    F1.HasType d [scheme] (.var 0) t := by
  induction h with
  | var | app => obtain ⟨_,eq⟩ := isLam; cases eq
  | lam ka body _ => exact specialize (.var rfl proper) ka (F1.Boundary.typing_is_proper body)
  | gen _ ih => exact .gen (ih isLam)
  | inst _ hk ih => exact .inst (ih isLam) hk
  | conv _ cv hk ih => exact .conv (ih isLam) cv hk

private theorem env_wf (d : List Kind) (n : Nat) : WellFormed d (context n) :=
  fun _ ht => (List.mem_replicate.mp ht).2 ▸ F1.HasKind.all (.var rfl)

/-- Every request of a term reaching a lambda is also a request served by
the single lookup of the scheme. The operand itself need not admit the scheme here. -/
theorem covers (path : Steps u (.lam c)) (req : F1.HasType [] (context n) u t) :
    Serves scheme t :=
  lookup_of_lambda (typing_steps req (env_wf [] n) path) ⟨c,rfl⟩

/-- Exact reverse head reduction for any number of uses and trailing
arguments. Only the operand needs an additional typing at the scheme. -/
theorem restore (first : F1.FirstContext d) (path : Steps u (.lam c))
    (hu : F1.HasType [] (context n) u scheme)
    (red : F1.HasType d (context n) (Splice.apps (inst b u) vs) t) :
    F1.HasType d (context n) (Splice.apps (.app (.lam b) u) vs) t := by
  obtain ⟨xs,_,each,replay⟩ := head_requests first red
  exact replay hu (fun a ha => covers path (each a ha))

/-- The actual operand and the reduct may start with different free names.
An exact bottom result is retained even when several local demands survive. -/
theorem expand_bottom (path : Steps u (.lam c)) (hu : F1.HasType [] (context n) u scheme)
    (red : FreeOperand.AtBottom (Splice.apps (inst b u) vs)) :
    FreeOperand.AtBottom (Splice.apps (.app (.lam b) u) vs) := by
  obtain ⟨j,hr⟩ := red
  exact ⟨max n j, restore trivial path (FreeOperand.grow hu (Nat.le_max_left ..))
    (FreeOperand.grow hr (Nat.le_max_right ..))⟩

theorem critical (bad : CriticalHead.Critical (Splice.apps (.app (.lam b) u) vs))
    (path : Steps u (.lam c)) : ¬ F1.HasType [] (context n) u scheme := by
  intro hu
  let red := Splice.apps (inst b u) vs
  let N := max n (SingleRedex.freeWidth red)
  have good : F1.Typable red := bad.smaller _ (.step (CriticalHead.beta_spine (.beta b u) vs))
  obtain ⟨t,head⟩ := CriticalHead.common_context (n := N) good (Nat.le_max_right ..)
  exact bad.fails ⟨[],context N,t,trivial,env_wf [] N,
    restore trivial path (FreeOperand.grow hu (Nat.le_max_left ..)) head⟩

/-- Wrap an open computation in an unused term binder, shifting its free names. -/
def discard (v : Term) : Term := .lam (rename Nat.succ v)

/-- A discarded argument turns a bottom typing into a universal arrow and
conversely. The equivalence holds before any β-reduction of the supplied v. -/
theorem discard_iff (n : Nat) (v : Term) :
    F1.HasType [] (context n) (discard v) scheme ↔
    F1.HasType [] (context n) v FreeHeadLowering.bottom := by
  constructor
  · intro hd
    have ident : F1.HasType [] (context n) Term.identity Rigid.unitTy :=
      by simpa only [rename_id, Rigid.unitTy] using
           (typing_rename F1.polymorphicIdentity id (g' := context n) (by simp))
    have applied := F1.HasType.app (specialize hd (F1.Boundary.typing_is_proper ident)
      (F1.HasKind.all (F1.HasKind.var rfl) : F1.HasKind [] FreeHeadLowering.bottom .star)) ident
    have step := typing_step applied (env_wf [] n) (.beta _ _)
    have undo : inst (rename Nat.succ v) Term.identity = v := by
      rw [inst, TermCandidates.subst_rename]
      exact (VariableSpine.subst_vars v id).trans (rename_id v)
    exact undo ▸ step
  · intro hv
    have shifted := CriticalHead.empty_to_kinds (d := [.star,.star]) hv
    have body : F1.HasType [.star,.star] (.var 1 :: context n) (rename Nat.succ v) (.var 0) :=
      .inst (typing_weaken_head shifted (.var 1)) (F1.HasKind.var (i := 0) rfl)
    have lam : F1.HasType [.star,.star] (context n) (discard v) (.arr (.var 1) (.var 0)) :=
      .lam (.var rfl) body
    apply F1.HasType.gen
    apply F1.HasType.gen
    simpa only [context, List.map_replicate, FreeHeadLowering.bottom, Ty.rename, upRen] using lam

/-- Does this variable occur in function position, including beneath binders
and inside arguments which another redex could later discard? -/
def calls (i : Nat) : Term → Bool
  | .var _ => false
  | .lam b => calls (i+1) b
  | .app f u => decide (f = .var i) || calls i f || calls i u

/-- A variable at an atomic type cannot be called anywhere in a typed subject. -/
theorem atomic_no_calls (typed : HasType d g m t)
    (look : g[i]? = some a) (atom : Conv a (.var j)) : calls i m = false := by
  induction typed generalizing i a j with
  | var => rfl
  | lam _ _ ih => exact ih (i := i+1) look atom
  | @app _ _ f _ _ _ hf hu ihf ihu =>
    have different : f ≠ Term.var i := by
      rintro rfl
      obtain ⟨impossible,_⟩ :=
        NormalSpine.atomic_head (.app hf hu) (.app .var) look atom
      cases impossible
    simp [calls, different, ihf look atom, ihu look atom]
  | gen _ ih =>
    exact ih (Finite.map_getElem? (Ty.rename Nat.succ) look) (ConversionNormal.convRename atom Nat.succ)
  | inst _ _ ih | conv _ _ _ ih => exact ih look atom

/-- In any lambda reduct at the universal arrow, the bound term variable
has a fresh atomic type and cannot be called anywhere. This also holds for
Fω, with arbitrary original assumptions and higher-order type operations. -/
theorem no_calls (h : HasType d g u scheme) (wf : ∀ a ∈ g, HasKind d a .star)
    (path : Steps u (.lam body)) : calls 0 body = false := by
  have hg := SpliceOmega.typing_steps h wf path
  have oneArg := NormalInversion.lambda_all (NormalInversion.lambda_all hg)
  obtain ⟨_,_,typed,dom,_⟩ := NormalInversion.arrow_lambda oneArg
  exact atomic_no_calls typed rfl dom

end FrontierResearch.Lowering.UniformArrowOperand
