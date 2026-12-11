import FrontierResearch.Lowering.FreeHeadStep
import FrontierResearch.Lowering.NeutralContext
import FrontierResearch.Lowering.UniformArrowOperand

/-! If the free-head bottom-typing conjecture fails, a failure already occurs
at a head redex with a function operand and several surviving requests. -/
namespace FrontierResearch.Lowering.BottomObstruction
open Problem5 Problem5.Omega Subject TermCandidates FreeOperand CriticalDemands

/-- Some reduct has a free variable in function position, with zero or more arguments. -/
def ReachesFree (m : Term) :=
  ∃ w, Steps m w ∧ FreeHeadLowering.freeHead 0 w = true

private abbrev bad (m : Term) := F1.Typable m ∧ least.holds m ∧ ¬ AtBottom m
private abbrev below := Relation.TransGen CriticalHead.Below

private theorem sn_first (h : F1.Typable m) : Strong m := by
  obtain ⟨_,_,_,wf,typed⟩ := F1.Embedding.typable_embed h
  exact OmegaNormalization.strong typed wf

private theorem minimal (accessible : Acc below m) (h : bad m) :
    ∃ v, bad v ∧ ∀ z, below z v → ¬ bad z := by
  classical
  induction accessible with
  | intro m _ ih =>
    by_cases smaller : ∃ z, below z m ∧ bad z
    · obtain ⟨z,rel,blocked⟩ := smaller
      exact ih z rel blocked
    · exact ⟨m,h,fun z rel blocked => smaller ⟨z,rel,blocked⟩⟩

private theorem under_spine (rel : below x f) (vs : List Term) : below x (Splice.apps f vs) := by
  induction vs generalizing f with
  | nil => exact rel
  | cons a vs ih => exact ih (.tail rel (.function (u := a)))

private theorem lambda_if_outside (sn : Strong u) (outside : ¬ least.holds u) :
    ∃ c, Steps u (.lam c) := by
  classical
  apply Classical.byContradiction
  intro absent
  apply outside
  refine ⟨sn,fun z path => ?_⟩
  cases z with
  | var | app => trivial
  | lam c => exact (absent ⟨c,path⟩).elim

/-- A precise form of the remaining counterexample search. All positive and
negative judgments concern the same raw applications. -/
structure Failure (b u : Term) (vs : List Term) : Prop where
  original : F1.Typable (Splice.apps (.app (.lam b) u) vs)
  computes : ReachesFree (Splice.apps (.app (.lam b) u) vs)
  lacks_bottom : ¬ AtBottom (Splice.apps (.app (.lam b) u) vs)
  reduct_bottom : AtBottom (Splice.apps (inst b u) vs)
  multiple : 2 ≤ FreeArgumentDemands.count 0 b
  operand_lambda : ∃ c, Steps u (.lam c)
  lacks_scheme : ∀ n, ¬ F1.HasType [] (context n) u UniformArrowOperand.scheme
  no_direct_step : ∀ {z}, Step (Splice.apps (.app (.lam b) u) vs) z →
    FreeHeadLowering.freeHead 0 z = false

/-- A failing result cannot already be traced to an outer free name through
the body, even if the head redex has further arguments. -/
theorem Failure.body_untraced (h : Failure b u vs) : ¬ HeadResultPath.FreePath 1 b := by
  intro body
  have trailing {f : Term} (p : HeadResultPath.FreePath 0 f) (xs : List Term) :
      HeadResultPath.FreePath 0 (Splice.apps f xs) := by
    induction xs generalizing f with
    | nil => exact p
    | cons a xs ih => exact ih (.app (a := a) p)
  exact h.lacks_bottom ((trailing (.beta (u := u) body) vs).at_bottom h.original)

/-- The unrestricted question has a negative answer exactly if this smaller
class contains a counterexample. The direction to the smaller class is an
existence theorem and need not preserve the initially supplied term. -/
theorem failure_iff :
    (∃ m, F1.Typable m ∧ ReachesFree m ∧ ¬ AtBottom m) ↔ ∃ b u vs, Failure b u vs := by
  constructor
  · rintro ⟨m,hm,reaches,lacks⟩
    have sn := sn_first hm
    obtain ⟨v,⟨hv,belongs,noBot⟩,smaller⟩ :=
      minimal (CriticalHead.accessible sn).transGen
        ⟨hm,NeutralContext.least_iff_free.mpr ⟨sn,reaches⟩,lacks⟩
    rcases CriticalHead.head_cases v with ⟨body,rfl⟩ | ⟨i,vs,rfl⟩ | ⟨b,u,vs,rfl⟩
    · exact (belongs.2 _ (.refl _)).elim
    · exact (noBot ⟨_,CriticalHead.free_spine_at_bottom hv (Nat.le_refl _)⟩).elim
    have st := CriticalHead.beta_spine (Step.beta b u) vs
    have operand := CriticalHead.operand_typable hv
    have redTyped : F1.Typable (Splice.apps (inst b u) vs) := by
      obtain ⟨d,g,t,first,wf,h⟩ := hv
      exact ⟨d,g,t,first,wf,SubjectPreservation.typing_step h wf st⟩
    have redBot : AtBottom (Splice.apps (inst b u) vs) := by
      classical
      apply Classical.byContradiction
      intro no
      exact smaller _ (.single (.step st)) ⟨redTyped,least.reduce st belongs,no⟩
    have noArg : ¬ AtBottom u := fun hu => noBot (expand_bottom hu redBot)
    have notLeast : ¬ least.holds u := fun hu =>
      smaller _ (under_spine (.single (.argument (f := .lam b))) vs) ⟨operand,hu,noArg⟩
    obtain ⟨c,toLam⟩ := lambda_if_outside (sn_first operand) notLeast
    refine ⟨b,u,vs,hv,(NeutralContext.least_iff_free.mp belongs).2,noBot,redBot,?_,
      ⟨c,toLam⟩,fun _ hu => noBot (UniformArrowOperand.expand_bottom toLam hu redBot),?_⟩
    · apply Classical.byContradiction
      intro small
      exact noBot (FreeOperand.expand (by omega) operand redBot)
    · intro z next
      cases eq : FreeHeadLowering.freeHead 0 z with
      | false => rfl
      | true => exact (noBot (FreeHeadStep.one_step next hv eq)).elim
  · rintro ⟨b,u,vs,problem⟩
    exact ⟨_,problem.original,problem.computes,problem.lacks_bottom⟩

end FrontierResearch.Lowering.BottomObstruction
