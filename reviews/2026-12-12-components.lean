import FrontierResearch

/-! Inhabited checks of projections, fixed prefixes and the last identity. -/

namespace IndependentComponentsReview

open FrontierResearch
open FrontierResearch.Problem5
open FrontierResearch.Problem5.Omega
open FrontierResearch.Lowering
open FrontierResearch.Lowering.Subject
open FrontierResearch.Lowering.SingleRedex
open FrontierResearch.Lowering.ObserverVariable
open FrontierResearch.Lowering.LiveCollapse
open FrontierResearch.Lowering.LiveComponents

private abbrev CD : Ty := LiveCollapse.D
private abbrev CB : Ty := LiveComponents.B

private theorem kw (d : List Kind) : HasKind d W .star :=
  .all (.all (.arr (.var rfl) (.arr (.var rfl) (.var rfl))))

private theorem kd (d : List Kind) : HasKind d CD .star :=
  .arr (kw d) (kw d)

private theorem kb : HasKind [] CB .star := by
  unfold CB LiveComponents.B LiveCollapse.P LiveApply.chooser
  exact .all (.arr (.var rfl) (.arr (kd [.star]) (.arr (kd [.star]) (kw [.star]))))

private theorem wfOpen : ∀ t ∈ [CD, CB], HasKind [] t .star := by
  intro t ht
  rcases List.mem_cons.mp ht with rfl | tail
  · exact kd []
  · rcases List.mem_singleton.mp tail with rfl
    exact kb

private theorem openB : HasType [] [CD, CB] (.var 1) CB :=
  .var rfl kb

private theorem openC : HasType [] [CD, CB] (.var 0) CD :=
  .var (by simp) (kd [])

example :
    HasType [] [CD, CB] (pack (.var 1) (.var 0)) V :=
  (source_iff (b := .var 1) (c := .var 0) wfOpen).mpr ⟨openB, openC⟩

example :
    HasType [] [CD, CB] (pack (.var 1) (.var 0)) V →
      HasType [] [CD, CB] (.var 1) CB ∧ HasType [] [CD, CB] (.var 0) CD :=
  fun h => (source_iff (b := .var 1) (c := .var 0) wfOpen).mp h

private abbrev closedB : Term := .lam (.lam (.lam Term.kestrel))

private theorem closedB_typed : HasType [] [] closedB CB := by
  unfold closedB CB LiveComponents.B LiveCollapse.P LiveApply.chooser
  apply HasType.gen
  apply HasType.lam (.var rfl)
  apply HasType.lam (kd [.star])
  apply HasType.lam (kd [.star])
  exact .gen (.gen (.lam (.var rfl) (.lam (.var rfl)
    (.var (i := 1) rfl (.var rfl)))))

private theorem closedC_typed : HasType [] [] Term.identity CD :=
  .lam (kw []) (.var rfl (kw []))

example : redexes closedB = 0 ∧ redexes Term.identity = 0 :=
  ⟨by decide, by decide⟩

example : HasType [] [] (pack closedB Term.identity) V :=
  (source_iff (b := closedB) (c := Term.identity) (by simp)).mpr
    ⟨closedB_typed, closedC_typed⟩

example : Steps (.app (pack closedB Term.identity) K) closedB ∧
    Steps (.app (pack closedB Term.identity) second) Term.identity :=
  projections closedB Term.identity

private theorem kwF1 (d : List Kind) :
    F1.HasKind d W .star :=
  .all (.all (.arr (.var rfl) (.arr (.var rfl) (.var rfl))))

private theorem kdF1 (d : List FrontierResearch.Problem5.Omega.Kind) :
    F1.HasKind d CD .star :=
  .arr (kwF1 d) (kwF1 d)

private theorem bF1 : F1.HasType [] [] closedB CB := by
  apply F1.HasType.gen
  apply F1.HasType.lam (.var rfl)
  apply F1.HasType.lam (kdF1 [.star])
  apply F1.HasType.lam (kdF1 [.star])
  exact .gen (.gen (.lam (.var rfl) (.lam (.var rfl)
    (.var (i := 1) rfl (.var rfl)))))

private theorem cF1 : F1.HasType [] [] Term.identity CD :=
  .lam (F1.HasKind.all (.all (.arr (.var rfl)
    (.arr (.var rfl) (.var rfl)))))
    (.var rfl (F1.HasKind.all (.all (.arr (.var rfl)
      (.arr (.var rfl) (.var rfl))))))

private theorem kbF1 : F1.HasKind [] CB .star := by
  unfold CB LiveComponents.B LiveCollapse.P LiveApply.chooser
  exact .all (.arr (.var rfl)
    (.arr (kdF1 [.star]) (.arr (kdF1 [.star]) (kwF1 [.star]))))

private theorem spineF1 : F1.HasType [] [] (spine closedB Term.identity) W := by
  have bAt : F1.HasType [] [] closedB
      (.arr CB (.arr CD (.arr CD W))) :=
    .inst bF1 kbF1
  have bb : F1.HasType [] [] (.app closedB closedB)
      (.arr CD (.arr CD W)) :=
    .app bAt bF1
  have bbc : F1.HasType [] [] (.app (.app closedB closedB) Term.identity)
      (.arr CD W) :=
    .app bb cF1
  exact .app bbc cF1

example : F1.Typable (spine closedB Term.identity) :=
  ⟨[], [], W, trivial, (by intro t mem; cases mem), spineF1⟩

example : F1.Typable
    (.app (pack closedB Term.identity) (pack closedB Term.identity)) :=
  low_iff.mpr (by
    exact ⟨[], [], W, trivial, (by intro t mem; cases mem), spineF1⟩)

end IndependentComponentsReview

namespace PrefixClientReview

open FrontierResearch
open FrontierResearch.Problem5
open FrontierResearch.Problem5.Omega
open FrontierResearch.Lowering
open FrontierResearch.Lowering.Subject
open FrontierResearch.Lowering.SingleRedex
open FrontierResearch.Lowering.FixedOperator
open FrontierResearch.Lowering.LivePrefix
open FrontierResearch.Lowering.ObserverVariable (W K)
open FrontierResearch.Lowering.LiveComponents (B)
open FrontierResearch.Lowering.LiveCollapse (D)

private abbrev U : Ty := Rigid.unitTy

private abbrev bottom : Ty := .all .star (.var 0)

private theorem bottom_kind : F1.HasKind [] bottom .star := .all (.var rfl)

private theorem context_wf : SubjectPreservation.WellFormed [] [bottom] := by
  intro t mem
  exact (List.mem_singleton.mp mem).symm ▸ bottom_kind

private theorem var_bottom : F1.HasType [] [bottom] (.var 0) bottom :=
  .var rfl bottom_kind

private theorem w_kind : F1.HasKind [] W .star :=
  .all (.all (.arr (.var rfl) (.arr (.var rfl) (.var rfl))))

private theorem identity_D : F1.HasType [] [] Term.identity D := by
  have body : F1.HasType [] [W] (.var 0) W := .var (by simp) w_kind
  exact .lam w_kind body

private theorem identity_K : F1.HasType [] [] (.app Term.identity K) W :=
  .app identity_D (IdentityOperator.k_first [] [])

-- A consumer whose result mentions its input type, λr s. s r r.
private abbrev dup : Term :=
  .lam (.lam (.app (.app (.var 0) (.var 1)) (.var 1)))

private abbrev dupTail : Ty :=
  .all .star (.arr (.arr (.var 1) (.arr (.var 1) (.var 0))) (.var 0))

private abbrev dupType : Ty :=
  .all .star (.arr (.var 0) dupTail)

private theorem dup_source : HasType [] [] dup dupType := by
  apply FrontierResearch.Problem5.Omega.HasType.gen
  apply FrontierResearch.Problem5.Omega.HasType.lam (.var rfl)
  apply FrontierResearch.Problem5.Omega.HasType.gen
  apply FrontierResearch.Problem5.Omega.HasType.lam
    (.arr (.var rfl) (.arr (.var rfl) (.var rfl)))
  exact .app
    (.app (.var (i := 0) rfl
      (.arr (.var rfl) (.arr (.var rfl) (.var rfl))))
      (.var (i := 1) rfl (.var rfl)))
    (.var (i := 1) rfl (.var rfl))

example : redexes dup = 0 := by decide

-- Quantify over G : (★ → ★) → ★ and actually use G in both positions.
private abbrev high : Kind := .arr (.arr .star .star) .star
private abbrev obs : Ty := .app (.var 0) (.abs .star (.var 0))
private abbrev highTail : Ty :=
  .all high (.arr (.arr (.var 1) (.arr (.var 1) obs)) obs)

private theorem highSource : HasType [] [] dup (consumer highTail) := by
  have k : HasKind [high, .star] obs .star :=
    .app (k := .arr .star .star) (.var rfl) (.abs (.var rfl))
  have kf : HasKind [high, .star] (.arr (.var 1) (.arr (.var 1) obs)) .star :=
    .arr (.var rfl) (.arr (.var rfl) k)
  exact .gen (.lam (.var rfl) (.gen (.lam kf
    (.app (.app (.var rfl kf) (.var (i := 1) rfl (.var rfl)))
      (.var (i := 1) rfl (.var rfl))))))

example : ∃ r, F1.HasType [] [] dup (consumer r) :=
  LivePrefix.lower highSource (by decide)

example : F1.Boundary.kindOrder high = 2 := by decide

-- The lowerer handles an input that is used twice.
example : ∃ r, F1.HasType [] [] dup (LivePrefix.consumer r) :=
  LivePrefix.lower (t := dupTail) dup_source (by decide)

example : F1.Typable (.app dup dup) :=
  (LivePrefix.self (t := dupTail) dup_source (by decide)).1

example : F1.Typable (.app Term.selfApp dup) :=
  (LivePrefix.self (t := dupTail) dup_source (by decide)).2

-- The recovered consumer scheme applies to a nonempty F₁ context.
example : F1.Typable (.app dup (.var 0)) := by
  obtain ⟨r, _, all⟩ := LivePrefix.uniform (t := dupTail) dup_source (by decide)
  have h := all var_bottom
  exact ⟨[], [bottom], _, trivial, context_wf, h⟩

example : F1.HasType [] [] early B := early_type
example : F1.HasType [] [] late B := late_type

-- Concrete closed prefix tests.
example : F1.Typable (stage early Term.identity) := by
  apply (early_low (c := Term.identity)).mpr
  exact ⟨[], [], W, trivial, (by intro _ h; cases h), identity_K⟩

example : F1.Typable (stage late Term.identity) := by
  apply (late_low (c := Term.identity)).mpr
  exact ⟨[], [], U, trivial, (by intro _ h; cases h), IdentityOperator.id_first [] []⟩

-- Concrete nonempty-context prefix test. Both directions are covered by the iff.
example : F1.HasType [] [bottom] (stage early (.var 0)) (Ty.arr D W) := by
  apply (early_iff (c := (.var 0)) (t := Ty.arr D W) context_wf).mpr
  have shifted : F1.HasType [] [D, bottom] (.var 1) D := by
    exact .inst (SubjectPreservation.typing_weaken_head var_bottom D)
      (.arr w_kind w_kind)
  have k : F1.HasType [] [D, bottom] K W := IdentityOperator.k_first [] [D, bottom]
  have body : F1.HasType [] [D, bottom] (.app (.var 1) K) W := .app shifted k
  exact .lam (by exact .arr w_kind w_kind) body

example : F1.Typable (stage late (.var 0)) := by
  apply (late_low (c := (.var 0))).mpr
  exact ⟨[], [bottom], bottom, trivial, context_wf, var_bottom⟩

end PrefixClientReview

namespace IndependentLastReview

open FrontierResearch
open FrontierResearch.Problem5
open FrontierResearch.Problem5.Omega
open FrontierResearch.Lowering
open FrontierResearch.Lowering.Subject
open FrontierResearch.Lowering.SingleRedex
open FrontierResearch.Lowering.ObserverVariable
open FrontierResearch.Lowering.LiveCollapse
open FrontierResearch.Lowering.LiveComponents
open FrontierResearch.Lowering.LiveLast
open FrontierResearch.Lowering.LivePrefix
open FrontierResearch.Lowering.FreeHeadLowering (bottom)
open FrontierResearch.Lowering.LinearExpansion

private abbrev DD : Ty := LiveCollapse.D

private theorem kb : F1.HasKind [] bottom .star :=
  .all (.var rfl)

private theorem wfOpen : SubjectPreservation.WellFormed [] [bottom, bottom] := by
  intro t ht
  have eq : t = bottom := by simpa using ht
  subst t
  exact kb

private abbrev f : Term := .var 1
private abbrev u : Term := .var 0
private abbrev gamma : List Ty := [bottom, bottom]

private theorem hf : F1.HasType [] gamma f bottom :=
  .var (by simp [gamma]) kb

private theorem hu : F1.HasType [] gamma u bottom :=
  .var (by simp [gamma]) kb

private theorem app_fu : F1.HasType [] gamma (.app f u) bottom := by
  have hf' : F1.HasType [] gamma f (.arr bottom bottom) :=
    .inst hf (F1.HasKind.arr (F1.Boundary.typing_is_proper hu) kb)
  exact .app hf' hu

example :
    F1.HasType [] gamma (head f u) T ∧
    F1.HasType [] gamma (.app (head f u) (head f u))
      (.arr DD (.arr bottom bottom)) ∧
    F1.HasType [] gamma (.app (.app (head f u) (head f u)) I)
      (.arr bottom bottom) ∧
    F1.HasType [] gamma (.app (.app Term.selfApp (head f u)) I)
      (.arr bottom bottom) :=
  prefixes hf hu

example : F1.HasType [] gamma (shared f u) bottom :=
  (first (f := f) (u := u) (t := bottom) wfOpen).1.mpr app_fu

example : F1.HasType [] gamma (copies f u) bottom :=
  (first (f := f) (u := u) (t := bottom) wfOpen).2.mpr app_fu

example : F1.HasType [] gamma (shared f u) bottom →
    F1.HasType [] gamma (.app f u) bottom :=
  fun h => (first (f := f) (u := u) (t := bottom) wfOpen).1.mp h

example : F1.HasType [] gamma (copies f u) bottom →
    F1.HasType [] gamma (.app f u) bottom :=
  fun h => (first (f := f) (u := u) (t := bottom) wfOpen).2.mp h

example : F1.Typable (shared f u) ∧ F1.Typable (copies f u) := by
  exact ⟨
    ⟨[], gamma, bottom, trivial, wfOpen, (first wfOpen).1.mpr app_fu⟩,
    ⟨[], gamma, bottom, trivial, wfOpen, (first wfOpen).2.mpr app_fu⟩⟩

private theorem idD : F1.HasType [] [] I DD :=
  .lam (F1.Boundary.typing_is_proper (IdentityOperator.k_first [] []))
    (.var rfl (F1.Boundary.typing_is_proper (IdentityOperator.k_first [] [])))

private theorem kW : F1.HasType [] [] K W :=
  IdentityOperator.k_first [] []

private theorem closedTest : Test (head I K) :=
  witness (p := I) (by decide) (by decide)
    (F1.Embedding.hasType_embed idD)

example : LiveLast.Shape (head I K) ∧
    HasType [] [] (head I K) B ∧
    F1.HasType [] [] (head I K) T :=
  closedTest

example :
    F1.HasType [] [] (.app I K) W :=
  .app idD kW

example : F1.HasType [] [] (shared I K) W :=
  (first (f := I) (u := K) (t := W) (by intro t mem; cases mem)).1.mpr
    (.app idD kW)

example : F1.HasType [] [] (copies I K) W :=
  (first (f := I) (u := K) (t := W) (by intro t mem; cases mem)).2.mpr
    (.app idD kW)

example :
    F1.HasType [] [] (.app (head I K) (head I K))
      (.arr DD (.arr bottom bottom)) ∧
    F1.HasType [] [] (LivePrefix.stage (head I K) I)
      (.arr bottom bottom) ∧
    F1.HasType [] [] (.app (.app Term.selfApp (head I K)) I)
      (.arr bottom bottom) ∧
    F1.HasType [] [] I DD ∧ ¬ F1.HasType [] [] I bottom :=
  boundary closedTest

example (b c : Term) :
    LinearSteps (.app (pack b c) (pack b c)) (spine b c) :=
  LiveComponents.path b c

end IndependentLastReview
