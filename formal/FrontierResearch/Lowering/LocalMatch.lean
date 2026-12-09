import FrontierResearch.Lowering.LocalProjection
import FrontierResearch.Lowering.Representability

/-! A finite, complete test for literal substitution of one constructor in
a known output. The depth correction recovers open witnesses beneath binders. -/
namespace FrontierResearch.Lowering.LocalMatch

open Problem5 Problem5.Omega ConversionCore ConversionNormal
open FiniteClients (liftSubN oneSub renameDepth)
open LocalProjection

def subterms (depth : Nat) (out : Ty) : List Ty :=
  out.rename (fun i => i - depth) :: (match out with
    | .var _ => []
    | .arr a b | .app a b => subterms depth a ++ subterms depth b
    | .all _ b | .abs _ b => subterms (depth + 1) b)

private theorem unshift (depth : Nat) (t : Ty) :
    (renameDepth depth t).rename (fun i => i - depth) = t := by
  induction depth with
  | zero =>
    rw [show (fun i : Nat => i - 0) = id from funext (fun i => Nat.sub_zero i)]
    exact renameId t
  | succ d ih =>
    simpa only [renameDepth, tyRR, Nat.succ_sub_succ_eq_sub] using ih

private theorem unused_index {i depth : Nat} (h : i ≠ depth) (w v : Ty) :
    liftSubN depth (oneSub w) i = liftSubN depth (oneSub v) i := by
  induction depth generalizing i with
  | zero => cases i with
    | zero => exact False.elim (h rfl)
    | succ => rfl
  | succ d ih => cases i with
    | zero => rfl
    | succ i => exact congrArg (Ty.rename Nat.succ) (ih (fun e => h (congrArg Nat.succ e)))

private theorem seen_or_unused (b : Ty) (d : Nat) (w v : Ty) :
    let out := b.subst (liftSubN d (oneSub w))
    w ∈ subterms d out ∨ out = b.subst (liftSubN d (oneSub v)) := by
  dsimp only
  induction b generalizing d with
  | var i =>
    by_cases eq : i = d
    · subst i
      left
      have atBinder := FiniteClients.liftSubN_at d (oneSub w) 0
      simp only [Nat.add_zero, oneSub] at atBinder
      simp only [Ty.subst, atBinder]
      have root (t : Ty) : t.rename (fun i => i - d) ∈ subterms d t := by
        cases t <;> exact List.mem_cons_self
      simpa only [unshift] using root (renameDepth d w)
    · exact .inr (unused_index eq _ _)
  | arr a b ia ib =>
    rcases ia d with ha | ha
    · exact .inl (List.mem_cons_of_mem _ (List.mem_append_left _ ha))
    rcases ib d with hb | hb
    · exact .inl (List.mem_cons_of_mem _ (List.mem_append_right _ hb))
    · exact .inr (by simp only [Ty.subst, ha, hb])
  | app a b ia ib =>
    rcases ia d with ha | ha
    · exact .inl (List.mem_cons_of_mem _ (List.mem_append_left _ ha))
    rcases ib d with hb | hb
    · exact .inl (List.mem_cons_of_mem _ (List.mem_append_right _ hb))
    · exact .inr (by simp only [Ty.subst, ha, hb])
  | all q b ih =>
    rcases ih (d+1) with h | h
    · exact .inl (List.mem_cons_of_mem _ h)
    · exact .inr (congrArg (Ty.all q) h)
  | abs q b ih =>
    rcases ih (d+1) with h | h
    · exact .inl (List.mem_cons_of_mem _ h)
    · exact .inr (congrArg (Ty.abs q) h)

/-- The caller supplies a source kind and two types read off the proof.
A closed filler covers the case where the bound variable is absent. -/
def pick (d : List Kind) (q : Kind) (body out : Ty) : Option Ty :=
  (filler q :: subterms 0 out).find? (fun w =>
    Representability.inferKind d w == some (cut q) && instantiate body w == out)

theorem pick_iff (d : List Kind) (q : Kind) (body out : Ty) :
    (pick d q body out).isSome = true ↔
      ∃ w, F1.HasKind d w (cut q) ∧ instantiate body w = out := by
  simp only [pick, List.find?_isSome, Bool.and_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨w, _, hk, he⟩
    exact ⟨w, Representability.infer_iff.mp hk, he⟩
  · rintro ⟨w, hk, rfl⟩
    rcases seen_or_unused body 0 w (filler q) with found | unused
    · exact ⟨w, List.mem_cons_of_mem _ found, Representability.infer_iff.mpr hk, rfl⟩
    · exact ⟨_, List.mem_cons_self, Representability.infer_iff.mpr (filler_kind q), unused.symm⟩

end FrontierResearch.Lowering.LocalMatch
