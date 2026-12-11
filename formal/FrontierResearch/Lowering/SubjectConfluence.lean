import FrontierResearch.Lowering.Subject
import FrontierResearch.Lowering.ConversionCore

/-! Ordinary β-reduction of raw subjects is confluent. The λ-fragment of the
existing unkinded constructor calculus is a retract: encoding preserves each
subject step, and reading a parallel constructor step back gives subject steps.
Neither map uses a typing judgment. -/
namespace FrontierResearch.Lowering.SubjectConfluence
open Problem5 Subject
open Problem5.Omega ConversionCore

private def code : Term → Ty
  | .var i => .var i
  | .lam b => .abs .star (code b)
  | .app f u => .app (code f) (code u)

-- These two extra cases make the map total. Images of subjects use neither.
private def readTerm : Ty → Term
  | .var i => .var i
  | .abs _ b | .all _ b => .lam (readTerm b)
  | .app f u | .arr f u => .app (readTerm f) (readTerm u)

private theorem read_code (m : Term) : readTerm (code m) = m := by
  induction m <;> simp_all [readTerm, code]

private theorem code_rename (m : Term) (r : Nat → Nat) :
    code (rename r m) = (code m).rename r := by
  induction m generalizing r <;> simp_all [code, rename, Ty.rename]

private theorem code_subst (m : Term) (s : Nat → Term) :
    code (subst s m) = (code m).subst (fun i => code (s i)) := by
  induction m generalizing s with
  | var => rfl
  | app f u ihf ihu => simp [code, subst, Ty.subst, ihf, ihu]
  | lam b ih =>
    simp only [subst, code, Ty.subst, ih, Ty.abs.injEq, true_and]
    congr 1
    funext i
    cases i <;> simp [lift, liftSub, code, code_rename]

private theorem read_rename (t : Ty) (r : Nat → Nat) :
    readTerm (t.rename r) = rename r (readTerm t) := by
  induction t generalizing r <;> simp_all [readTerm, Ty.rename, rename]

private theorem read_subst (t : Ty) (s : Nat → Ty) :
    readTerm (t.subst s) = subst (fun i => readTerm (s i)) (readTerm t) := by
  induction t generalizing s with
  | var => rfl
  | arr f u ihf ihu | app f u ihf ihu => simp [Ty.subst, readTerm, subst, ihf, ihu]
  | all k b ih | abs k b ih =>
    simp only [Ty.subst, readTerm, subst, ih, Term.lam.injEq]
    congr 1
    funext i
    cases i <;> simp [liftSub, lift, readTerm, read_rename]

private theorem code_inst (b u : Term) :
    code (inst b u) = instantiate (code b) (code u) := by
  rw [inst, code_subst, instantiate]
  congr 1
  funext i
  cases i <;> rfl

private theorem read_inst (b u : Ty) :
    readTerm (instantiate b u) = inst (readTerm b) (readTerm u) := by
  rw [instantiate, read_subst, inst]
  congr 1
  funext i
  cases i <;> rfl

private theorem code_step (step : Step m n) : Par (code m) (code n) := by
  induction step with
  | beta b u => rw [code_inst]; exact .beta (parRefl _) (parRefl _)
  | lam _ ih => exact .abs ih
  | left _ ih => exact .app ih (parRefl _)
  | right _ ih => exact .app (parRefl _) ih

private theorem code_path (path : Steps m n) : Star (code m) (code n) := by
  induction path with
  | refl => exact .refl
  | cons step _ ih => exact starTrans (.tail .refl (code_step step)) ih

private theorem read_parallel (p : Par a b) : Steps (readTerm a) (readTerm b) := by
  induction p with
  | var => exact .refl _
  | arr _ _ ihf ihu | app _ _ ihf ihu => exact ihf.under_app ihu
  | all _ ih | abs _ ih => exact ih.under_lam
  | beta _ _ ihb ihu =>
    rw [read_inst]
    exact (ihb.under_lam.under_app ihu).trans (.cons (.beta _ _) (.refl _))

private theorem read_path (path : Star a b) : Steps (readTerm a) (readTerm b) := by
  induction path with
  | refl => exact .refl _
  | tail _ step ih => exact ih.trans (read_parallel step)

/-- Any two finite raw β-reduction paths from one term can be joined. -/
theorem join (left : Steps m p) (right : Steps m q) :
    ∃ z, Steps p z ∧ Steps q z := by
  obtain ⟨t, hp, hq⟩ := starConfluent parDiamond (code_path left) (code_path right)
  exact ⟨readTerm t, by simpa only [read_code] using read_path hp,
    by simpa only [read_code] using read_path hq⟩

end FrontierResearch.Lowering.SubjectConfluence
