import FrontierResearch.Lowering.LocalCutsExample

/-! The same two-input conflict can occur at a variable lookup. There is no
quantifier introduction there to inline. Two independent target columns still
give the closed lambda its exact instance result. -/
namespace FrontierResearch.Lowering.LocalResidual

open Problem5 Problem5.Omega LocalConflict LocalTrace LocalClasses LocalCuts OmegaTrace

private abbrev scheme := Ty.all Rigid.high body
private theorem sk : HasKind [] scheme .star := .all body_kind

def use : Trace [] [scheme] (.var 0) (instantiate body inspect) :=
  .inst (.var rfl sk) inspect_kind

def closed : Trace [] [] Term.identity (.arr scheme (instantiate body inspect)) := .lam sk use

private def introduced (t : Trace d g m a) : Bool :=
  match t with
  | .gen _ => true
  | .conv v _ _ => introduced v
  | _ => false

private def guards (t : Trace d g m a) : Prop :=
  match t with
  | .var _ _ => True
  | .lam _ v | .gen v | .conv v _ _ => guards v
  | .app f u => guards f ∧ guards u
  | @Trace.inst d _ _ q b a v _ => guards v ∧ (InstanceClass d q b a ∨ introduced v = true)

private theorem path_guards {g : List Ty} {body : Trace (q :: d) (g.map (Ty.rename Nat.succ)) m b}
    {v : Trace d g m z} (h : Through body v) : introduced v = true ∧ (guards body → guards v) := by
  induction h with
  | gen => exact ⟨rfl, id⟩
  | conv _ _ _ ih => exact ih

private theorem necessary (t : Trace d g m a) (r : Ready t) : guards t := by
  induction r with
  | var => trivial
  | lam _ _ ih | gen _ ih | conv _ _ _ ih => exact ih
  | app _ _ ih ia => exact ⟨ih, ia⟩
  | inst _ _ cls ih => exact ⟨ih, .inl cls⟩
  | cut p _ _ ih => exact ⟨(path_guards p).2 ih, .inr (path_guards p).1⟩

private theorem fails : ¬ guards use := by
  intro ok
  rcases ok.2 with cls | h
  · have accept := covered_accepts LocalConflict.trace ⟨trivial, cls⟩
    rw [LocalConflict.rejects] at accept
    cases accept
  · cases h

theorem no_cut_at_lookup : ¬ Ready use := fun ok => fails (necessary use ok)

theorem closed_outside_class : ¬ Ready closed := fun ok => fails (necessary closed ok)

def scheme2 : Ty := .all .star (.all .star (.arr (.var 1) (.arr (.var 0) (.var 1))))
private theorem sk2 : F1.HasKind [] scheme2 .star :=
  .all (.all (.arr (.var rfl) (.arr (.var rfl) (.var rfl))))

theorem two_column_lookup :
    HasType [] [] Term.identity (.arr scheme (instantiate body inspect)) ∧
    F1.HasType [] [] Term.identity (.arr scheme2 result) := by
  have lookup : F1.HasType [] [scheme2] (.var 0) scheme2 := .var rfl sk2
  have uk : F1.HasKind [] Rigid.unitTy .star := .all (.arr (.var rfl) (.var rfl))
  exact ⟨closed.typing, .lam sk2 (.inst (.inst lookup uk) (.arr uk uk))⟩

end FrontierResearch.Lowering.LocalResidual
