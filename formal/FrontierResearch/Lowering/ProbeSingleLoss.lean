import FrontierResearch.Lowering.ProbeWide
import FrontierResearch.Lowering.ProbeSingleRedex
import FrontierResearch.Lowering.ProbeSingleStep

/-! If Q166 fails, one innermost contraction must be able to change
the minimum from two to at most one, even after ignoring all easy steps. -/
namespace FrontierResearch.Lowering.ProbeSingleLoss

open Problem5 Problem5.Omega Subject SubjectPreservation
open SingleRedex FixedOperator ProbePadding ProbeSingleStep
open TermCandidates ProbeSingleRedex SmallestWitness

def Small (m : Term) := ∃ j, F1.FirstKind j ∧ Fits [j] [] [] m

private theorem wf : WellFormed [] [] := by simp [WellFormed]

private theorem along (h : Fits r [] [] m) (steps : Steps m n) :
    Fits r [] [] n := by
  obtain ⟨a,typed,shape⟩ := h
  exact ⟨a,typing_steps typed wf steps,shape⟩

/-- Keep an actual witness at two proper binders and specify the
failure at all first-order singletons. -/
structure Last (m : Term) : Prop where
  wide : Fits [.star,.star] [] [] m
  fails : ¬ Small m
  afterStep : ∀ n, Step m n → Small n

theorem Last.after (h : Last m) (first : Step m n) (rest : Steps n u) : Small u := by
  obtain ⟨j,hj,typed⟩ := h.afterStep n first
  exact ⟨j,hj,along typed rest⟩

private theorem last_of (acc : Strong m) (wide : Fits [.star,.star] [] [] m)
    (bad : ¬ Small m) : ∃ n, Steps m n ∧ Last n := by
  induction acc with
  | intro m _ ih =>
    by_cases all : ∀ n, Step m n → Small n
    · exact ⟨m,.refl _,wide,bad,all⟩
    obtain ⟨n,fail⟩ := Classical.not_forall.mp all
    obtain ⟨step,no⟩ := Classical.not_imp.mp fail
    obtain ⟨p,path,h⟩ := ih n step (along wide (.cons step (.refl _))) no
    exact ⟨p,.cons step path,h⟩

private theorem lambda_path (path : Steps m n) (eq : m = .lam b) :
    ∃ u, n = .lam u := by
  induction path generalizing b with
  | refl => exact ⟨b,eq⟩
  | cons step _ ih =>
    rw [eq] at step
    cases step with | lam inner => exact ih rfl

theorem find (typed : Fits r [] [] (.lam b)) (fails : ¬ Small (.lam b)) :
    ∃ c, Steps (.lam b) (.lam c) ∧ Last (.lam c) := by
  have wide := ProbeWide.retype (r := [.star,.star]) wf typed
    ⟨inferInstance,inferInstance,trivial⟩ (by decide)
  obtain ⟨_,ht,_⟩ := typed
  have acc := OmegaNormalization.strong (F1.Embedding.hasType_embed ht) (by simp)
  obtain ⟨n,path,last⟩ := last_of acc wide fails
  obtain ⟨c,rfl⟩ := lambda_path path rfl
  exact ⟨c,path,last⟩

theorem Last.hard (h : Last m) (e : Hit b v m n) : Hard b v := by
  obtain ⟨_,typed,_⟩ := h.wide
  have scope := source_scope (F1.Embedding.hasType_embed typed)
  have arg := first_descendant e.descendant ⟨[],[],_,trivial,wf,typed⟩
  apply boundary e arg
  intro restore
  obtain ⟨j,hj,_,ht,pair⟩ := h.afterStep _ e.step
  exact h.fails ⟨j,hj,_,restore wf scope ht,pair⟩

theorem Last.rejected (h : Last (.lam b)) : ProbeSingle.allowed b = false := by
  obtain ⟨_,typed,_⟩ := h.wide
  cases eq : ProbeSingle.allowed b with
  | false => rfl
  | true => exact (h.fails ⟨.star,inferInstance,ProbeSingle.fit
      ⟨inferInstance,trivial⟩ (by decide) eq typed⟩).elim

/-- The only remaining single-step implication needed for the full
closed-input test. No assumption about a fixed receiver occurs here. -/
theorem one_iff : (∀ b, One (.lam b)) ↔
    ∀ b x v n, Hit x v (.lam b) n → redexes x = 0 → redexes v = 0 →
      (∀ {a u z}, Hit a u (.lam b) z → Hard a u) →
      ProbeSingle.allowed b = false → Fits [.star,.star] [] [] (.lam b) →
      (∀ u, Step (.lam b) u → Small u) → Small n → Small (.lam b) := by
  constructor
  · exact fun all b _ _ _ _ _ _ _ _ old _ _ => all b _ old
  · intro restore b r typed
    apply Classical.byContradiction
    intro bad
    obtain ⟨c,_,h⟩ := find typed bad
    apply h.fails
    rcases innermost (.lam c) with norm | ⟨x,v,n,e,l,r⟩
    · have ok := ProbeSingle.normal_allowed (b := c) norm
      rw [h.rejected] at ok
      contradiction
    exact restore _ _ _ _ e l r (fun hit => h.hard hit)
      h.rejected h.wide h.afterStep (h.afterStep n e.step)

end FrontierResearch.Lowering.ProbeSingleLoss
