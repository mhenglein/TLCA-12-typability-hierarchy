import FrontierResearch.Lowering.LiveShare
import FrontierResearch.Lowering.CriticalAlignment

/-! At the same argument type, changing just the function's result
can repair a self-call conflict even at the exact three-round limit. -/
namespace FrontierResearch.Lowering.LiveChoice
open Problem5 Problem5.Omega Subject SubjectPreservation SingleRedex
open LiveEmbed (ExactThree)
open LiveShare (Pair Joined)
open Sweep (run)
open CriticalDemands (Serves)

abbrev U := Rigid.unitTy
abbrev I := Term.identity
def control : Term := .lam (.app (.app (.app I I) I) (.var 0))
def delay : Term := .lam (.app (.app Term.selfApp I) (.var 0))

private theorem ku : F1.HasKind d U .star := .all (.arr (.var rfl) (.var rfl))

private def Offers (f : Term) :=
  ∀ {d g p}, F1.HasKind d p .star → F1.HasType d g f (.arr p p)

private theorem simple : Offers (.app (.app I I) I) := by
  intro d g p k
  have iden {t} (kt : F1.HasKind d t .star) : F1.HasType d g I (.arr t t) :=
    .lam kt (.var rfl kt)
  have arr := F1.HasKind.arr k k
  exact .app (.app (iden (.arr arr arr)) (iden arr)) (iden k)

private theorem double : Offers (.app Term.selfApp I) := by
  intro d g p k
  have iden : F1.HasType d g I U :=
    .gen (.lam (.var rfl) (.var rfl (.var rfl)))
  have v : F1.HasType d (U :: g) (.var 0) U := .var rfl ku
  have h : F1.HasType d g (.app Term.selfApp I) U :=
    .app (.lam ku (.app (.inst v ku) v)) iden
  exact .inst h k

def Bounds (m : Term) :=
  freeWidth m = 0 ∧ ExactThree m ∧ ExactThree (.app Term.selfApp m) ∧
    run 3 m = I ∧ run 3 (.app Term.selfApp m) = I

theorem rounds : Bounds delay ∧ Bounds control := by
  simp only [Bounds,ExactThree,← Sweep.three_iff,← Sweep.two_iff]
  decide

abbrev V := Ty.arr U (.arr U U)

/-- Even an unrestricted declaration cannot supply this particular pair. -/
theorem no_common (h : run 3 m = I) : ¬ CriticalAlignment.ClosedCommon m [V,U] := by
  rintro ⟨p,source,uses⟩
  have path : Steps m I := by
    have d := Sweep.trace 3 m
    rw [h] at d
    obtain ⟨_,a,_,b,_,c,rfl⟩ := d
    exact a.steps.trans (b.steps.trans c.steps)
  have typedI := SpliceOmega.typing_steps source (by simp) path
  have input := uses U (by simp)
  have fn := uses V (by simp)
  have opened := QuantifiedClients.open_at (ks := [.star]) (t := .arr (.var 0) (.var 0))
    (LocalKinding.proper typedI) input
  exact NormalInversion.arrow_not_all
    (IdentitySchemes.shared_endpoints typedI (by rfl) opened (by rfl) fn).sym

def Choice (m : Term) :=
  Pair m U (.arr U U) ∧ ¬ Joined m U (.arr U U) ∧
    Joined m U U ∧ F1.Typable (.app Term.selfApp m)

private theorem choose (offer : Offers f) (bounds : Bounds (.lam (.app f (.var 0)))) :
    Choice (.lam (.app f (.var 0))) := by
  let m := Term.lam (.app f (.var 0))
  have sc : freeWidth m = 0 := bounds.1
  have h : F1.HasType [] [] m U :=
    .gen (.lam (.var rfl) (.app (offer (.var rfl)) (.var rfl (.var rfl))))
  have valid : Pair m U (.arr U U) := by
    unfold Pair
    rw [sc]
    exact ⟨.lam ku (.inst (.app (offer ku) (.var rfl ku)) ku),h⟩
  have bad : ¬ Joined m U (.arr U U) := by
    unfold Joined
    rw [sc]
    rintro ⟨p,hp,s⟩
    exact no_common bounds.2.2.2.1 ⟨p,F1.Embedding.hasType_embed hp,
      fun t mem => F1.Embedding.hasType_embed (s t mem)⟩
  have good : Joined m U U := by
    unfold Joined
    rw [sc]
    have var : Serves U U := .var rfl ku
    have fn : Serves U (.arr U U) := .inst var ku
    exact ⟨U,h,by simpa using And.intro fn var⟩
  exact ⟨valid,bad,good,LiveShare.shared.mpr ⟨U,U,good⟩⟩

theorem choices : Choice delay ∧ Choice control :=
  ⟨choose double rounds.1,choose simple rounds.2⟩

private theorem hard : ThreeCore.Hard (.app Term.selfApp delay) := by
  intro b a k n hit
  have shape : b = ThreeDelay.body ∧ (a = I ∨ a = delay) := by
    unfold delay Term.selfApp I Term.identity at *
    cases hit
    repeat' first | exact ⟨rfl,.inl rfl⟩ | exact ⟨rfl,.inr rfl⟩ |
      (rename_i h; cases h)
  rcases shape with ⟨rfl,rfl|rfl⟩
  · exact ⟨by decide,by simp [I,Term.identity],fun _ => .inr ⟨by decide,_,rfl⟩⟩
  · exact ⟨by decide,by simp [delay],fun _ => .inr ⟨by decide,_,rfl⟩⟩

/-- The full test from C233 is inhabited and does not imply failure. -/
theorem passes : ThreeRoot.Test ThreeDelay.body delay I ∧
    F1.Typable (.app Term.selfApp delay) := by
  obtain ⟨pair,bad,_,typed⟩ := choices.1
  have parts : ThreeRoot.Smaller (.app Term.selfApp delay) := by
    intro n h
    cases h with
    | function => exact FixedResultReduction.function_typable typed
    | argument => exact FixedResultReduction.argument_typable typed
    | step s => exact CriticalSpine.after typed (.cons s (.refl _))
  have path := Sweep.trace 3 (.app Term.selfApp delay)
  rw [rounds.1.2.2.2.2] at path
  refine ⟨⟨⟨path,rfl,by decide,by decide,by simp [delay]⟩,parts,hard,by decide,?_,
    ⟨_,_,_,pair.1,pair.2,bad⟩,?_⟩,typed⟩
  · rintro ⟨_,h⟩
    exact FreeHeadLowering.lambda_not_bottom (F1.Embedding.hasType_embed h)
  · intro nf
    exact ((by decide : redexes delay ≠ 0) nf).elim

end FrontierResearch.Lowering.LiveChoice
