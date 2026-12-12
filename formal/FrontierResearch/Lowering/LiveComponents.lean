import FrontierResearch.Lowering.LiveCollapse
import FrontierResearch.Lowering.PolymorphicExpansion

/-! Read the two components of λx.x b c by projections. The source
type splits exactly. In the target only b b c c needs to be typed. -/
namespace FrontierResearch.Lowering.LiveComponents
open Problem5 Problem5.Omega Subject SingleRedex FixedOperator LinearExpansion
open LiveCollapse (P D V Collapse)
open ObserverVariable (K W)

def B := Ty.all .star (P (.var 0))
def body (b c : Term) := Term.app (.app (.var 0) (rename Nat.succ b)) (rename Nat.succ c)
def pack (b c : Term) := Term.lam (body b c)
def spine (b c : Term) := Term.app (.app (.app b b) c) c
def second := Term.lam (.lam (.var 0))

private theorem open_body (b c u : Term) : inst (body b c) u = .app (.app u b) c := by
  change Term.app (.app u (inst (rename Nat.succ b) u)) (inst (rename Nat.succ c) u) = _
  rw [SpliceOmega.inst_rename, SpliceOmega.inst_rename]

theorem projections (b c : Term) :
    Steps (.app (pack b c) K) b ∧ Steps (.app (pack b c) second) c := by
  constructor
  · apply Steps.cons (.beta _ _)
    rw [open_body]
    apply Steps.cons (.left (.beta _ _))
    apply Steps.cons (.beta _ _)
    change Steps (inst (rename Nat.succ b) c) b
    rw [SpliceOmega.inst_rename]
    exact .refl _
  · apply Steps.cons (.beta _ _)
    rw [open_body]
    exact .cons (.left (.beta _ _)) (.cons (.beta _ _) (.refl _))

private theorem kw : HasKind d W .star :=
  .all (.all (.arr (.var rfl) (.arr (.var rfl) (.var rfl))))
private theorem kd : HasKind d D .star := .arr kw kw
private theorem kp (k : HasKind d x .star) : HasKind d (P x) .star :=
  .arr k (.arr kd (.arr kd kw))

/-- No normality or restriction on intermediate constructor kinds. -/
theorem source_iff (wf : ∀ t ∈ g, HasKind d t .star) :
    HasType d g (pack b c) V ↔ HasType d g b B ∧ HasType d g c D := by
  constructor
  · intro h
    have fresh : HasKind (.star :: d) (.var 0) .star := .var rfl
    have shifted := PointwiseSource.under_binder h .star
    have selectB := HasType.inst (.inst shifted fresh) (kp fresh)
    have left : HasType (.star :: d) (g.map (Ty.rename Nat.succ))
        K (.arr (P (.var 0)) (.arr D (P (.var 0)))) :=
      .lam (kp fresh) (.lam kd (.var (i := 1) rfl (kp fresh)))
    have selectC := HasType.inst (.inst h kw) kd
    have right : HasType d g second (.arr (P W) (.arr D D)) :=
      .lam (kp kw) (.lam kd (.var rfl kd))
    have shiftedWF : ∀ t ∈ g.map (Ty.rename Nat.succ), HasKind (.star :: d) t .star := by
      intro t mem
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp mem
      exact ProducersSyntax.omega_rename (wf _ hu) (fun {_ _} h => h)
    exact ⟨.gen (SpliceOmega.typing_steps (.app selectB left) shiftedWF (projections b c).1),
      SpliceOmega.typing_steps (.app selectC right) wf (projections b c).2⟩
  · rintro ⟨hb,hc⟩
    have k : HasKind (.star :: .star :: d) (.var 1) .star := .var rfl
    have x := HasType.inst
      (PointwiseSource.under_binder (PointwiseSource.under_binder hb .star) .star) k
    have y := PointwiseSource.under_binder (PointwiseSource.under_binder hc .star) .star
    have kh : HasKind (.star :: .star :: d) LiveCollapse.headType .star :=
      .arr (kp k) (.arr kd (.var rfl))
    refine .gen (.gen (.lam kh (.app (.app (.var rfl kh) ?_) ?_)))
    · exact SpliceOmega.typing_rename x Nat.succ (fun {i _} hx => hx)
    · exact SpliceOmega.typing_rename y Nat.succ (fun {i _} hy => hy)

private theorem fresh (m : Term) (r : Nat → Nat) (i : Nat)
    (h : ∀ j, i ≠ r j) : occurrences i (rename r m) = 0 := by
  induction m generalizing i r with
  | var j => simp [rename, occurrences, h]
  | lam b ih =>
    apply ih (upRen r) (i+1)
    rintro (_|j)
    · exact Nat.succ_ne_zero _
    · exact fun eq => h j (Nat.succ.inj eq)
  | app f a l u => simp [rename, occurrences, l r i h, u r i h]

theorem once (b c : Term) : occurrences 0 (body b c) = 1 := by
  have no := fun m => fresh m Nat.succ 0 (fun j => Nat.zero_ne_add_one j)
  simp [body, occurrences, no]

/-- Each contraction uses the binder exactly once. The variables of
the two components can overlap, and neither needs a closed typing. -/
theorem path (b c : Term) : LinearSteps (.app (pack b c) (pack b c)) (spine b c) := by
  apply LinearSteps.cons (.beta _ _ (once b c))
  rw [open_body]
  apply LinearSteps.cons (.left (.beta _ _ (once b c)))
  rw [open_body]
  exact .refl _

theorem first_iff (wf : SubjectPreservation.WellFormed d g) :
    F1.HasType d g (.app (pack b c) (pack b c)) t ↔ F1.HasType d g (spine b c) t :=
  ⟨fun h => SubjectPreservation.typing_steps h wf (subject_steps_of_linear (path b c)),
   fun h => PolymorphicExpansion.reverse_steps (path b c) h wf⟩

theorem low_iff :
    F1.Typable (.app (pack b c) (pack b c)) ↔ F1.Typable (spine b c) := by
  constructor <;> rintro ⟨d,g,t,ok,wf,h⟩ <;> refine ⟨d,g,t,ok,wf,?_⟩
  · exact (first_iff wf).mp h
  · exact (first_iff wf).mpr h

theorem high (hb : HasType [] [] b B) (hc : HasType [] [] c D) :
    HasType [] [] (spine b c) W := by
  have packed := (source_iff (d := []) (g := []) (by simp)).mpr ⟨hb,hc⟩
  exact SpliceOmega.typing_steps (LiveCollapse.high packed).1 (by simp)
    (subject_steps_of_linear (path b c))

/-- An equivalent form of the full question with independent source
judgments and only applications connecting the closed normal inputs. -/
theorem collapse_iff : Collapse ↔ ∀ b c, redexes b = 0 → redexes c = 0 →
    HasType [] [] b B → HasType [] [] c D → F1.Typable (spine b c) := by
  constructor
  · intro all b c _ _ hb hc
    exact all _ ⟨[],[],W,by simp,high hb hc⟩
  · intro test
    apply collapse_iff_applications.mpr
    intro p _ nf _ hp
    have packed : HasType [] [] (pack (LiveApply.selectArg K) p) V :=
      LiveCollapse.supply hp
    obtain ⟨hb,hc⟩ := (source_iff (by simp)).mp packed
    have low := low_iff.mpr (test _ _ (by decide) nf hb hc)
    exact LiveApply.low.2.mp low

end FrontierResearch.Lowering.LiveComponents
