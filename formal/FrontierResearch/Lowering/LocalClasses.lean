import FrontierResearch.Lowering.LocalTrace

/-! Two sufficient conditions read from each source elimination. Ordinary
eliminations always work. At a high binder, any arrow pattern can repeat a
single observation. Its argument may be open, depend on H, and contain
higher-order redexes. The constructor supplied at that use is arbitrary. -/
namespace FrontierResearch.Lowering.LocalClasses

open Problem5 Problem5.Omega ConversionKeys ConversionNormal LocalKinding LocalProjection LocalTrace
open Shared OmegaTrace

theorem cut_first (q : Kind) [h : F1.FirstKind q] : cut q = q := by
  suffices aux : ∀ k, F1.firstKind k = true → cut k = k from aux q h.ok
  intro k
  induction k with
  | star => exact fun _ => rfl
  | arr j k _ ih => cases j with
    | star => exact fun ok => congrArg (Kind.arr .star) (ih ok)
    | arr => exact fun no => by cases no

theorem raw_first (h : F1.HasKind d t k) : raw d t = t := by
  induction h with
  | var => rfl
  | arr _ _ ia ib => simp only [raw, ia, ib]
  | all _ ih => simp only [raw, cut_first, ih]
  | abs _ ih => simp only [raw, ih]
  | app hf _ ih ia =>
    simp only [raw, ProducersReadback.infer_iff.mpr (F1.Embedding.hasKind_embed hf), ih, ia]

theorem project_first (h : F1.HasKind d t k) :
    project (F1.Embedding.hasKind_embed h) = (key (F1.Embedding.hasKind_embed h)).val :=
  raw_first (F1.conv_wellKinded (ConversionReflection.key_in_f1 h)).2

theorem inst_congr {b b' a a' : Ty} (cb : Conv b b') (ca : Conv a a') :
    Conv (instantiate b a) (instantiate b' a') :=
  (Conv.beta (k := .star)).sym.trans ((Conv.app (.abs cb) ca).trans .beta)

theorem ordinary_step (hb : F1.HasKind (q :: d) b .star) (ha : F1.HasKind d a q) :
    stepOK (F1.Embedding.hasKind_embed hb) (F1.Embedding.hasKind_embed ha) = true := by
  apply (stepOK_iff _ _).mpr
  right
  rw [project_first hb, project_first ha, project_first (F1.Boundary.kind_instantiate hb ha)]
  exact (inst_congr (key _).property.2.sym (key _).property.2.sym).trans (key _).property.2

theorem project_pattern (p : Pattern) (h : HasKind d t .star) :
    project (p.omegaKind h) = p.fill (project h) := by
  induction p with
  | hole => rfl
  | arr a b ia ib =>
    change project (HasKind.arr (a.omegaKind h) (b.omegaKind h)) = .arr _ _
    rw [project_arr (a.omegaKind h) (b.omegaKind h), ia, ib]

private theorem head_kind (hg : HasKind (Rigid.high :: d) g Rigid.unary) :
    HasKind (Rigid.high :: d) (.app (.var 0) g) .star := .app (.var rfl) hg

theorem project_head (hg : HasKind (Rigid.high :: d) g Rigid.unary) :
    project (head_kind hg) = .var 0 := by
  unfold project
  rw [key_of_normal _ (.app .var (key hg).property.1 (by intro _ _ h; cases h))
    (.app (.refl (a := .var 0)) (key hg).property.2)]
  rfl

/-- The instantiated output can itself contain further high binders. The local
witness is the projection of the whole observed component after substitution. -/
theorem uniform_step (p : Pattern) (hg : HasKind (Rigid.high :: d) g Rigid.unary)
    (hf : HasKind d f Rigid.high) :
    stepOK (p.omegaKind (head_kind hg)) hf = true := by
  let leaf := head_kind hg
  let out := kind_inst leaf hf
  have expand : instantiate (p.fill (.app (.var 0) g)) f =
      p.fill (instantiate (.app (.var 0) g) f) := p.sub _ _
  have same := project_conv (kind_inst (p.omegaKind leaf) hf) (p.omegaKind out) (expand ▸ Conv.refl)
  apply (stepOK_iff _ _).mpr
  refine .inl ⟨project out, project_kind out, ?_⟩
  rw [project_pattern p leaf, project_head hg, same, project_pattern p out]
  exact p.sub _ _

/-- The test allows source conversions on either side of the comparison. -/
theorem step_body_conv (hb : HasKind (q :: d) b .star) (hc : HasKind (q :: d) c .star)
    (ha : HasKind d a q) (eq : Conv b c) : stepOK hb ha = stepOK hc ha := by
  have e1 := project_conv hb hc eq
  have e2 := project_conv (kind_inst hb ha) (kind_inst hc ha) (inst_congr eq .refl)
  apply Bool.eq_iff_iff.mpr
  simp only [stepOK_iff, e1, e2]

/-- This class mentions only the kind grammar, input syntax and β-conversion.
It places no bound on the term, nesting depth, or number of eliminations. -/
inductive InstanceClass (d : List Kind) : Kind → Ty → Ty → Prop where
  | ordinary (body : Representability.inferKind (q :: d) b = some .star)
      (argument : Representability.inferKind d a = some q) : InstanceClass d q b a
  | uniform (p : Pattern) (hg : HasKind (Rigid.high :: d) g Rigid.unary)
      (eq : Conv b (p.fill (.app (.var 0) g))) : InstanceClass d Rigid.high b a

def covered (t : Trace d g m a) : Prop :=
  match t with
  | .var _ _ => True
  | .lam _ b => covered b
  | .app f u => covered f ∧ covered u
  | .gen v => covered v
  | @Trace.inst d _ _ q b a v _ => covered v ∧ InstanceClass d q b a
  | .conv v _ _ => covered v

theorem covered_accepts (t : Trace d g m a) (h : covered t) : accepts t = true := by
  induction t with
  | var => rfl
  | lam _ _ ih => exact ih h
  | app _ _ i j => exact Bool.and_eq_true_iff.mpr ⟨i h.1, j h.2⟩
  | gen _ ih => exact ih h
  | inst v ha ih =>
    apply Bool.and_eq_true_iff.mpr
    refine ⟨ih h.1, ?_⟩
    cases h.2 with
    | ordinary b a => exact ordinary_step (Representability.infer_iff.mp b) (Representability.infer_iff.mp a)
    | uniform p hg eq =>
      rw [step_body_conv (unAll (proper v.typing)) (p.omegaKind (head_kind hg)) ha eq]
      exact uniform_step p hg ha
  | conv _ _ _ ih => exact ih h

theorem covered_typable (t : Trace d g m a) (h : covered t) (wf : ∀ x ∈ g, HasKind d x .star) :
    F1.Typable m := typable t (covered_accepts t h) wf

end FrontierResearch.Lowering.LocalClasses
