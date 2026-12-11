import FrontierResearch.Lowering.FreeOperand
import FrontierResearch.Lowering.SubjectConfluence
import FrontierResearch.Lowering.OmegaNormalization

/-! A typable argument that computes a free head belongs to every reducibility
candidate. No Fω-typable open context filled with this argument can diverge.
The conclusion is about raw reduction, independent of any syntactic bottom typing. -/
namespace FrontierResearch.Lowering.NeutralContext
open Problem5 Subject TermCandidates FreeHeadLowering SingleRedex

private theorem step_free (st : Step m n) (free : freeHead 0 m = true) :
    freeHead 0 n = true := by
  induction st with
  | beta => cases free
  | lam => cases free
  | left _ ih => exact ih free
  | right => exact free

private theorem path_free (path : Steps m n) (free : freeHead 0 m = true) :
    freeHead 0 n = true := by
  induction path with
  | refl => exact free
  | cons st _ ih => exact ih (step_free st free)

private theorem path_lambda (path : Steps m n) (h : ∃ b, m = .lam b) :
    ∃ c, n = .lam c := by
  induction path with
  | refl => exact h
  | cons st _ ih =>
    obtain ⟨b,rfl⟩ := h
    cases st with | lam => exact ih ⟨_, rfl⟩

/-- Joining two paths would force their common reduct to start with both a
free variable and a λ. Reductions within arguments or under λ do not change
either head. -/
theorem free_excludes_lambda (path : Steps m w) (free : freeHead 0 w = true)
    (toN : Steps m n) : NonLambda n := by
  cases n with
  | var | app => trivial
  | lam b =>
    obtain ⟨z, left, right⟩ := SubjectConfluence.join path toN
    obtain ⟨c, rfl⟩ := path_lambda right ⟨b,rfl⟩
    cases path_free left free

private theorem normal_head (m : Term) (hn : redexes m = 0) (head : NonLambda m) :
    freeHead 0 m = true := by
  induction m with
  | var i => simp [freeHead]
  | lam => cases head
  | app f u ih _ =>
    change _ + redexes f + redexes u = 0 at hn
    apply ih (by omega)
    cases f with
    | var | app => trivial
    | lam b =>
      change 1 + redexes (.lam b) + redexes u = 0 at hn
      omega

/-- Exact operational description of the intersection of all candidates. A
free-head reduct may still have redexes anywhere inside its arguments. -/
theorem least_iff_free : least.holds m ↔ Strong m ∧ ∃ w, Steps m w ∧ freeHead 0 w = true := by
  constructor
  · rintro ⟨sn,safe⟩
    obtain ⟨w,path,hn⟩ := sn.normalizes
    exact ⟨sn,w,path,normal_head w hn (safe w path)⟩
  · rintro ⟨sn,w,path,free⟩
    exact ⟨sn, fun _ => free_excludes_lambda path free⟩

/-- Each occurrence of the hole may be used, discarded or duplicated in the
typed context. Substitution shifts free names under binders. -/
theorem fill (ctx : Omega.Typable m) (hv : Strong v) (path : Steps v w)
    (free : freeHead 0 w = true) : Strong (inst m v) := by
  apply OmegaNormalization.strong_subst_least ctx (one v)
  intro i
  cases i with
  | zero => exact least_iff_free.mpr ⟨hv,w,path,free⟩
  | succ i => exact least.variable i

/-- The source argument may have its own unrelated F₁ environment. -/
theorem fill_typable (ctx : Omega.Typable m) (hv : F1.Typable v) (path : Steps v w)
    (free : freeHead 0 w = true) : Strong (inst m v) := by
  obtain ⟨_,_,_,wf,typed⟩ := F1.Embedding.typable_embed hv
  exact fill ctx (OmegaNormalization.strong typed wf) path free

end FrontierResearch.Lowering.NeutralContext
