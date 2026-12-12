import FrontierResearch

/-! Inhabited checks for the two-round operand theorem, the exact-three
boundary and the reduction of the unbounded problem. -/

namespace IndependentLiveReview
open FrontierResearch FrontierResearch.Problem5 FrontierResearch.Problem5.Omega
open FrontierResearch.Lowering
open Subject SingleRedex FixedOperator NormalHead
open BatchSpec
open LiveReplay
open Sweep
open FreeHeadLowering (bottom)

private abbrev I : Term := Term.identity
private abbrev D : Term := Term.selfApp
/- A root contraction duplicates the non-variable operand I under a free
   head.  The endpoint deliberately retains the redex I h. -/
private abbrev body213 : Term :=
  .app (.app (.var 1) (.app I (.var 1)))
    (.app (.app (.var 1) (.var 0)) (.var 0))
private abbrev duplicated : Term := .app (.lam body213) I
private abbrev endpoint213 : Term :=
  .app (.app (.var 0) (.app I (.var 0)))
    (.app (.app (.var 0) I) I)
private theorem duplicated_dev : Develop duplicated endpoint213 :=
  .beta (.refl body213) (.refl I) (by decide)

private theorem endpoint213_fits : Fits (ThreeUniform.env [bottom]) bottom endpoint213 := by
  simp [Fits, accepts, LiveReplay.read, RoundPairTyping.extendTypes, I, Term.identity, ThreeUniform.env, output, bottom]

private theorem duplicated_typable : F1.Typable duplicated := by
  have kb : F1.HasKind [] bottom .star := .all (.var rfl)
  have wf : SubjectPreservation.WellFormed [] [bottom] := by
    intro _ h
    simp only [List.mem_singleton.mp h]
    exact kb
  have h := LiveReplay.typing duplicated_dev wf (by decide) kb endpoint213_fits
  exact ⟨[], [bottom], _, trivial, wf, h⟩

example : redexes endpoint213 = 1 := by decide
example : F1.Typable duplicated := duplicated_typable

/- A one-round operand redex duplicates I under a free head and exposes a
   normal, active function returning a function. -/
private abbrev qBody : Term :=
  .lam (.lam (.app (.var 1) (.app (.app (.var 3) (.var 2)) (.var 2))))
private abbrev activeOperand : Term := .app (.lam qBody) I
private abbrev activeImage : Term :=
  .lam (.lam (.app (.var 1) (.app (.app (.var 2) I) I)))
private theorem active_dev : Develop activeOperand activeImage := by
  exact .beta (.refl qBody) (.refl I) (by decide)

example : redexes activeImage = 0 := by decide
example : Active activeImage := by
  change redexes (inst _ I) ≠ 0
  decide
example : Returns activeImage := by
  change True
  trivial
example : 0 < occurrences 0 qBody := by decide

private abbrev activeSource : Term := .app D activeOperand
private abbrev activeEndpoint : Term := Sweep.run 3 activeSource
private theorem active_path : Path 3 activeSource activeEndpoint := Sweep.trace 3 activeSource
private theorem active_endpoint_normal : redexes activeEndpoint = 0 := by decide

example : F1.Typable activeSource :=
  LiveSelf.one active_path active_endpoint_normal active_dev (by decide)

end IndependentLiveReview

namespace IndependentLive215216
open FrontierResearch FrontierResearch.Problem5 FrontierResearch.Problem5.Omega
open FrontierResearch.Lowering
open Subject SubjectPreservation SingleRedex FixedOperator NormalHead
open BatchSpec (Active Returns Limits Once)
open FreeHeadLowering (bottom)
open LiveRoles LiveRoles.Role LiveTypes
open LivePair LiveTwo
open Sweep

private abbrev I : Term := Term.identity
private abbrev D : Term := Term.selfApp

/- An operand whose residual redex is D I.  It needs two parallel rounds
   before the active, returning lambda is normal. -/
private abbrev delayedBody : Term :=
  .app (.var 1) (.app (.var 2) (.app D I))
private abbrev delayed : Term := .lam (.lam delayedBody)
private abbrev delayedNormal : Term :=
  .lam (.lam (.app (.var 1) (.app (.var 2) I)))
private abbrev source216 : Term := .app D delayed
private abbrev endpoint216 : Term := Sweep.run 3 source216

private theorem delayed_two : SelfSteps.Two delayed := by
  refine ⟨Sweep.step delayed, Sweep.step (Sweep.step delayed),
    Sweep.develops delayed, Sweep.develops (Sweep.step delayed), ?_⟩
  decide

private theorem delayed_image : Sweep.step (Sweep.step delayed) = delayedNormal := by
  rfl

example : redexes (Sweep.step delayed) ≠ 0 := by decide
example : redexes delayedNormal = 0 := by decide
example : normalDevelopment delayed = none := by decide
example : Active delayedNormal := by
  change redexes (inst _ I) ≠ 0
  decide
example : Returns delayedNormal := by
  change True
  trivial

private theorem endpoint216_normal : redexes endpoint216 = 0 := by decide

example : F1.Typable source216 :=
  LiveTwo.two (Sweep.trace 3 source216) endpoint216_normal delayed_two

/- The first complete image can still hide the leading lambda: D L first
   yields L L, and only the second round exposes the active result. -/
private abbrev hiddenLambda : Term :=
  .lam (.lam (.lam (.app (.var 1) (.app (.var 3) (.var 2)))))
private abbrev hiddenOperand : Term := .app D hiddenLambda
private abbrev hiddenSource : Term := .app D hiddenOperand
private abbrev hiddenEndpoint : Term := Sweep.run 3 hiddenSource

private theorem hidden_two : SelfSteps.Two hiddenOperand := by
  refine ⟨Sweep.step hiddenOperand, Sweep.step (Sweep.step hiddenOperand),
    Sweep.develops hiddenOperand, Sweep.develops (Sweep.step hiddenOperand), ?_⟩
  decide

example : normalDevelopment hiddenOperand = none := by decide
example : redexes (Sweep.step hiddenOperand) ≠ 0 := by decide
example : redexes (Sweep.step (Sweep.step hiddenOperand)) = 0 := by decide
example : Active (Sweep.step (Sweep.step hiddenOperand)) := by
  change redexes (inst _ I) ≠ 0
  decide
example : redexes hiddenEndpoint ≠ 0 := by decide
example : ¬ ∃ w, Path 3 hiddenSource w ∧ redexes w = 0 := by
  intro h
  have canonical : redexes hiddenEndpoint = 0 := (Sweep.normal_iff).mpr h
  have notCanonical : ¬ redexes hiddenEndpoint = 0 := by decide
  exact notCanonical canonical

/- One copied lambda is called once on a marked input z and once on an
   ordinary input y.  h and y are free/bottom. X is fixed proper. -/
private abbrev X : Ty := Rigid.unitTy
private theorem kX : F1.HasKind [] X .star :=
  .all (.arr (.var rfl) (.var rfl))
private def roles215 : Nat → Role
  | 0 => arrow
  | _ => free
private def types215 : Nat → Ty
  | 0 => X
  | _ => bottom
private abbrev z215 : Term := .var 0
private abbrev y215 : Term := .var 1
private abbrev h215 : Term := .var 2
private abbrev copied215 : Term := .lam (.app (.var 0) (.var 2))
private abbrev body215 : Term :=
  .app (.app (.var 3) (.app (.var 0) (.var 1)))
    (.app (.var 0) (.var 2))
private abbrev source215 : Term := .app (.lam body215) copied215
private abbrev middle215 : Term :=
  .app (.app h215 (.app copied215 z215)) (.app copied215 y215)
private abbrev endpoint215 : Term :=
  .app (.app h215 (.app z215 y215)) (.app y215 y215)
private abbrev context215 : List Ty := [slot false X arrow X, bottom, bottom]

private theorem source215_first : Develop source215 middle215 := by
  exact .beta (.refl body215) (.refl copied215) (by decide)

private theorem source215_second : Develop middle215 endpoint215 := by
  have zstep : Develop (.app copied215 z215) (.app z215 y215) :=
    .beta (.refl (.app (.var 0) (.var 2))) (.refl z215) (by decide)
  have ystep : Develop (.app copied215 y215) (.app y215 y215) :=
    .beta (.refl (.app (.var 0) (.var 2))) (.refl y215) (by decide)
  exact .app (.app (.refl h215) zstep) ystep

private theorem good215 : Good false roles215 endpoint215 := by
  simp [Good, Can, role, roles215, after]

private theorem wf215 : WellFormed [] context215 := by
  intro p mem
  have mem' : p = slot false X arrow X ∨ p = bottom := by
    simpa [context215] using mem
  rcases mem' with rfl | rfl
  · exact .arr kX kX
  · exact .all (.var rfl)

private theorem agrees215 :
    ∀ i, 0 < occurrences i source215 → context215[i]? =
      some (slot false X (roles215 i) (types215 i)) := by
  intro i use
  cases i with
  | zero => rfl
  | succ i =>
    cases i with
    | zero => rfl
    | succ i =>
      cases i with
      | zero => rfl
      | succ i => simp [occurrences] at use

private theorem source215_typed :
    ∃ p, F1.HasType [] context215 source215 p ∧
      Fits false roles215 types215 X middle215 endpoint215 p :=
  LivePair.typing source215_first source215_second good215 kX wf215 agrees215

private theorem source215_bottom : F1.HasType [] context215 source215 bottom := by
  obtain ⟨p,typed,fit⟩ := source215_typed
  have hp : p = bottom := by
    simpa [Fits, Result, call, roles215] using fit.1
  simpa [hp] using typed

example : F1.Typable source215 := by
  exact ⟨[],context215,bottom,trivial,wf215,source215_bottom⟩

end IndependentLive215216

namespace LiveEmbedCheck
open FrontierResearch FrontierResearch.Problem5 FrontierResearch.Lowering
open FrontierResearch.Lowering.LiveEmbed
open FrontierResearch.Lowering.SingleRedex
open FrontierResearch.Lowering.Sweep
open FrontierResearch.Lowering.SelfSteps
open FrontierResearch.Lowering.ThreeDelay

private abbrev m := ThreeDelay.source
private abbrev a := LiveEmbed.operand m

private theorem source_path : Path 3 m ThreeDelay.result := ThreeDelay.three.1
private theorem source_nf : redexes ThreeDelay.result = 0 := ThreeDelay.three.2.1
private theorem source_not_two : ¬ Two m := ThreeDelay.three.2.2

private theorem operand_three : Three a := by
  have source_run_nf : redexes (run 3 m) = 0 :=
    (normal_iff.mpr ⟨_, source_path, source_nf⟩)
  have operand_run_nf : redexes (run 3 a) = 0 := by
    rw [LiveEmbed.counts]
    exact source_run_nf
  exact three_iff.mp operand_run_nf

private theorem operand_not_two : ¬ Two a := by
  intro two
  have operand_run_nf : redexes (run 2 a) = 0 := two_iff.mpr two
  have source_run_nf : redexes (run 2 m) = 0 := by
    rw [← LiveEmbed.counts]
    exact operand_run_nf
  exact source_not_two (two_iff.mp source_run_nf)

private theorem self_three : Three (.app Term.selfApp a) := by
  have p := LiveEmbed.path (m := m) (w := ThreeDelay.result)
    (by decide : freeWidth m = 0) source_path source_nf
  exact three_iff.mp (normal_iff.mpr ⟨_, p.1, p.2⟩)

example : LiveEmbed.Target a := by
  refine ⟨?_, (LiveEmbed.active m).1, (LiveEmbed.active m).2,
    ⟨operand_three, operand_not_two⟩, self_three⟩
  exact LiveEmbed.width (by decide : freeWidth m = 0)

end LiveEmbedCheck

namespace LiveChoiceCheck
open FrontierResearch FrontierResearch.Problem5 FrontierResearch.Problem5.Omega
open FrontierResearch.Lowering
open FrontierResearch.Lowering.SingleRedex
open FrontierResearch.Lowering.FreeHeadLowering (bottom)
open FrontierResearch.Lowering.CriticalDemands (context Serves)
open FrontierResearch.Lowering.Sweep
open FrontierResearch.Lowering.SelfSteps
open FrontierResearch.Lowering.ProbeSingleLocal (AtDepth Required)

open FrontierResearch.Lowering.LiveShare
open FrontierResearch.Lowering.LiveChoice

-- The two requested closed controls are inhabited by the public theorem.
example : Pair delay U (.arr U U) := choices.1.1
example : ¬ Joined delay U (.arr U U) := choices.1.2.1
example : Joined delay U U := choices.1.2.2.1
example : Pair control U (.arr U U) := choices.2.1
example : ¬ Joined control U (.arr U U) := choices.2.2.1
example : Joined control U U := choices.2.2.2.1
example : ThreeRoot.Test ThreeDelay.body delay I := passes.1
example : F1.Typable (.app Term.selfApp delay) := passes.2
example : ¬ CriticalAlignment.ClosedCommon delay [V,U] :=
  no_common rounds.1.2.2.2.1

-- A nonempty open context: x is the only free term variable, declared at ⊥.
private abbrev X : Term := .var 0
private theorem kU : F1.HasKind [] U .star := .all (.arr (.var rfl) (.var rfl))
private theorem kBottom : F1.HasKind [] bottom .star := .all (.var rfl)
private theorem xBottom : F1.HasType [] (context 1) X bottom :=
  .var (by simp [context]) kBottom
private theorem xU : F1.HasType [] (context 1) X U := by
  exact .inst xBottom kU
private theorem xArrow : F1.HasType [] (context 1) X (.arr U U) := by
  exact .inst xBottom (.arr kU kU)

-- The same open variable supports both copies, and the shared declaration U
-- serves both requests in the `Joined` test.
example : Pair X U U := ⟨xArrow, xU⟩
private theorem xJoined : Joined X U U := by
  refine ⟨U, xU, ?_⟩
  intro t mem
  rcases List.mem_cons.mp mem with rfl | tail
  · exact .inst (.var rfl kU) kU
  · rcases List.mem_singleton.mp tail with rfl
    exact .var rfl kU
example : F1.Typable (.app X X) := copied.mpr ⟨U,U,xArrow,xU⟩
example : F1.Typable (.app X X) ↔ ∃ p q, Pair X p q := copied
example : F1.Typable (.app Term.selfApp X) := shared.mpr ⟨U, U, xJoined⟩
example : F1.Typable (.app Term.selfApp X) ↔ ∃ p q, Joined X p q := shared

-- Independent replay of the exhaustive redex case split used by `hard`.
private theorem redex_shape : ∀ {b a k n},
    AtDepth b a k (.app Term.selfApp delay) n →
      b = ThreeDelay.body ∧ (a = I ∨ a = delay) := by
  intro b a k n hit
  unfold delay Term.selfApp I Term.identity at *
  cases hit
  repeat' first | exact ⟨rfl, .inl rfl⟩ | exact ⟨rfl, .inr rfl⟩ |
    (rename_i h; cases h)

example : ThreeCore.Hard (.app Term.selfApp delay) := by
  intro b a k n hit
  have shape := redex_shape hit
  rcases shape with ⟨rfl, rfl | rfl⟩
  · exact ⟨by decide, by simp [I,Term.identity],
      fun _ => .inr ⟨by decide, _, rfl⟩⟩
  · exact ⟨by decide, by simp [delay],
      fun _ => .inr ⟨by decide, _, rfl⟩⟩

end LiveChoiceCheck

namespace MarkedLambdaClient
open FrontierResearch FrontierResearch.Problem5 FrontierResearch.Problem5.Omega
open FrontierResearch.Lowering
open Subject SubjectPreservation SingleRedex FixedOperator NormalHead
open FreeHeadLowering (bottom)
open LiveRoles LiveRoles.Role LiveTypes LivePair

private abbrev X : Ty := Rigid.unitTy
private abbrev n : Term := .lam (.app (.var 0) (.var 1))
private abbrev e : Nat → Role := fun _ => free
private abbrev t : Nat → Ty := fun _ => bottom
private abbrev g : List Ty := [bottom]

private theorem kX : F1.HasKind [] X .star :=
  .all (.arr (.var rfl) (.var rfl))

private theorem good_n : Good false e n := by
  simp [Good, Can, role, LiveRoles.add, e]

private theorem wf : WellFormed [] g := by
  intro p hp
  rcases List.mem_singleton.mp (by simpa [g] using hp) with rfl
  exact .all (.var rfl)

private theorem agrees :
    ∀ i, 0 < occurrences i n → g[i]? = some (slot false X (e i) (t i)) := by
  intro i h
  cases i with
  | zero => rfl
  | succ i => simp [occurrences] at h

private theorem obtained :
    ∃ p, F1.HasType [] g n p ∧ Fits false e t X n n p := by
  exact LivePair.typing (.refl n) (.refl n) good_n kX wf agrees

example : F1.Typable n := by
  obtain ⟨p,hp,_⟩ := obtained
  exact ⟨[],g,p,True.intro,wf,hp⟩

example : F1.HasType [] g n (.all .star (.arr (mark false X) (.var 0))) := by
  obtain ⟨p,hp,fit⟩ := obtained
  have scheme := fit.2 _ _ rfl rfl
  have nofixed : ¬ Good false (add fixed e) (.app (.var 0) (.var 1)) := by
    simp [Good, Can, role, LiveRoles.add, e]
  have arrowgood : Good false (add arrow e) (.app (.var 0) (.var 1)) := by
    simp [Good, Can, role, LiveRoles.add, e]
  unfold Scheme at scheme
  rcases scheme with ⟨hfixed, _⟩ | ⟨hnofixed, hrest⟩
  · exact (nofixed hfixed).elim
  · rcases hrest with ⟨_, ⟨r, eq, out⟩⟩ | ⟨hnarrow, _⟩
    · have er : r = .var 0 := out
      rw [eq, er] at hp
      exact hp
    · exact (hnarrow arrowgood).elim

end MarkedLambdaClient

namespace OpenApplicationReview
open FrontierResearch
open FrontierResearch.Problem5
open FrontierResearch.Problem5.Omega
open FrontierResearch.Lowering
open FrontierResearch.Lowering.Subject
open FrontierResearch.Lowering.SingleRedex
open FrontierResearch.Lowering.FreeHeadLowering (bottom)
open FrontierResearch.Lowering.LiveApply

private theorem kBottom : F1.HasKind [] bottom .star :=
  .all (.var rfl)

private theorem wfBottoms : SubjectPreservation.WellFormed [] [bottom, bottom] := by
  intro t mem
  rcases List.mem_cons.mp mem with rfl | tail
  · exact kBottom
  · rcases List.mem_singleton.mp tail with rfl
    exact kBottom

private abbrev f : Term := .var 1
private abbrev u : Term := .var 0
private abbrev g : List Ty := [bottom, bottom]

private theorem uBottom : F1.HasType [] g u bottom :=
  .var rfl kBottom

private theorem fBottom : F1.HasType [] g f bottom :=
  .var (by simp [g]) kBottom

private theorem fArrow : F1.HasType [] g f (.arr bottom bottom) :=
  .inst fBottom (.arr kBottom kBottom)

private theorem appType : F1.HasType [] g (.app f u) bottom :=
  .app fArrow uBottom

example : F1.HasType [] g (LiveApply.shared f u) bottom :=
  (LiveApply.first (f := f) (u := u) (t := bottom) wfBottoms).1.mpr appType

example : F1.HasType [] g (LiveApply.copies f u) bottom :=
  (LiveApply.first (f := f) (u := u) (t := bottom) wfBottoms).2.mpr appType

private theorem omegaWf : ∀ r ∈ g, HasKind [] r .star :=
  fun r mem => F1.Embedding.hasKind_embed (by
    rcases List.mem_cons.mp mem with rfl | tail
    · exact kBottom
    · rcases List.mem_singleton.mp tail with rfl
      exact kBottom)

example : HasType [] g (LiveApply.shared f u) bottom :=
  (LiveApply.omega (f := f) (u := u) (t := bottom) omegaWf).1.mpr
    (F1.Embedding.hasType_embed appType)

example : HasType [] g (LiveApply.copies f u) bottom :=
  (LiveApply.omega (f := f) (u := u) (t := bottom) omegaWf).2.mpr
    (F1.Embedding.hasType_embed appType)

end OpenApplicationReview

namespace ConcreteReview
open FrontierResearch
open FrontierResearch.Problem5
open FrontierResearch.Problem5.Omega
open FrontierResearch.Lowering
open FrontierResearch.Lowering.Subject
open FrontierResearch.Lowering.SingleRedex
open FrontierResearch.Lowering.ObserverVariable
open FrontierResearch.Lowering.LiveApply
open FrontierResearch.Lowering.LiveCollapse
open FrontierResearch.Lowering.NonErasingControl

private theorem kW (d : List Kind) : F1.HasKind d W .star :=
  .all (.all (.arr (.var rfl) (.arr (.var rfl) (.var rfl))))

private theorem pD : F1.HasType [] [] Term.identity LiveCollapse.D :=
  .lam (kW []) (.var rfl (kW []))

private theorem kK : F1.HasType [] [] K W := by
  apply F1.HasType.gen
  apply F1.HasType.gen
  apply F1.HasType.lam (.var rfl)
  apply F1.HasType.lam (.var rfl)
  exact .var (i := 1) rfl (.var rfl)

private theorem appPK : F1.HasType [] [] (.app Term.identity K) W :=
  .app pD kK

example : F1.Typable (.app Term.identity K) :=
  ⟨[], [], W, ⟨trivial, (by intro t mem; cases mem), appPK⟩⟩

example : F1.Typable (LiveApply.copies Term.identity K) :=
  LiveApply.low.2.mpr ⟨[], [], W, ⟨trivial, (by intro t mem; cases mem), appPK⟩⟩

example : F1.Typable (LiveApply.shared Term.identity K) :=
  LiveApply.low.1.mpr ⟨[], [], W, ⟨trivial, (by intro t mem; cases mem), appPK⟩⟩

private theorem pDOmega : HasType [] [] Term.identity LiveCollapse.D :=
  F1.Embedding.hasType_embed pD

example :
    Shape (LiveApply.value Term.identity K) ∧
      F1.Typable (LiveApply.value Term.identity K) ∧
      HasType [] [] (LiveApply.copies Term.identity K) W ∧
      HasType [] [] (LiveApply.shared Term.identity K) W :=
  let h := LiveCollapse.root (p := Term.identity) (by decide) (by decide) pDOmega
  ⟨h.1, h.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩

example : HasType [] [] (LiveApply.value Term.identity K) V :=
  LiveCollapse.supply pDOmega

example : HasType [] [] (.app Term.identity K) W :=
  .app pDOmega (F1.Embedding.hasType_embed kK)

example : F1.HasType [] [] Term.identity (Ty.arr W W) := pD

example : Collapse ↔
    ∀ l, freeWidth l = 0 → redexes l = 0 →
      HasType [] [] l V → LiveCollapse.HasPair l :=
  LiveCollapse.normal_iff

example : (∀ m, HasType [] [] m (Ty.arr W W) →
    F1.Typable (.app m K)) →
    Collapse := by
  intro h
  exact LiveCollapse.projection_iff.mpr
    (fun p _ _ _ op => LiveApply.low.1.mpr (h p op))

example : HasPair (LiveApply.value Term.identity K) :=
  (LiveCollapse.pair_iff (by decide)).mpr
    (LiveApply.low.2.mpr ⟨[], [], W, trivial, (by intro t mem; cases mem), appPK⟩)

example : Collapse ↔ ∀ l, Shape l → HasType [] [] l V → HasPair l :=
  LiveCollapse.shape_iff

end ConcreteReview
