import FrontierResearch.Lowering.LocalShared
import FrontierResearch.Lowering.Representability

/-!
# Certified bidirectional introduction for finite schemes

`analyse` is a structural, executable bidirectional checker for the
beta-normal arrow fragment of F₁.  A lambda is checked against an arrow by
checking its domain kind and then analysing its body in the extended term
context.  A variable or application is checked by synthesis: variables read a
well-kinded declaration, and an application synthesizes an arrow for its
function, checks the argument against the domain, and returns the codomain.

The public `check` opens every recovered input column as an ordinary `∀★`,
shifts live target declarations beneath those binders, and checks the open
`SlotExpr.first` body.  Structural recursion on the raw term supplies the
termination argument directly, so no external target typing is supplied.

Completeness is stated for the explicit beta-normal arrow relation below.  It
contains neutral variables and neutral application spines, plus checked
lambdas.  It is intentionally not a completeness theorem for F₁ conversion,
type instantiation, or arbitrary Curry derivations.
-/

namespace FrontierResearch
namespace Lowering
namespace SchemeIntro

open Problem5
open Problem5.Omega
open Problem5.F1
open Finite
open FiniteClients
open LocalShared

/-! ## Structural bidirectional analysis -/

def matchesType (actual : Option Ty) (expected : Ty) : Bool :=
  match actual with
  | some a => a == expected
  | none => false

/-- Synthesize a type and return a checking function for one raw term. -/
def analyse : Term → List Kind → List Ty → Option Ty × (Ty → Bool)
  | .var i, d, g =>
      let inferred :=
        match g[i]? with
        | some a =>
            if Representability.inferKind d a == some .star then some a else none
        | none => none
      (inferred, matchesType inferred)
  | .app f u, d, g =>
      let fn := analyse f d g
      let arg := analyse u d g
      let inferred :=
        match fn.1 with
        | some (.arr a b) => if arg.2 a then some b else none
        | _ => none
      (inferred, matchesType inferred)
  | .lam body, d, g =>
      (none, fun expected =>
        match expected with
        | .arr a b =>
            if Representability.inferKind d a == some .star then
              (analyse body d (a :: g)).2 b
            else false
        | _ => false)

/-- The synthesis projection used by the neutral application spine. -/
def synth (d : List Kind) (g : List Ty) (m : Term) : Option Ty :=
  (analyse m d g).1

/-- The checking projection used by the public checker. -/
def checkAt (d : List Kind) (g : List Ty) (m : Term) (a : Ty) : Bool :=
  (analyse m d g).2 a

/-! ## Soundness -/

private theorem analyse_sound (m : Term) :
    (∀ (d : List Kind) (g : List Ty) (a : Ty),
      checkAt d g m a = true → F1.HasType d g m a) ∧
    (∀ (d : List Kind) (g : List Ty) (a : Ty),
      synth d g m = some a → F1.HasType d g m a) := by
  induction m with
  | var i =>
      constructor
      · intro d g a h
        generalize hv : g[i]? = q
        cases q with
        | none => simp [checkAt, analyse, matchesType, hv] at h
        | some t =>
            generalize hk : Representability.inferKind d t = k
            cases k with
            | none => simp [checkAt, analyse, matchesType, hv, hk] at h
            | some k' =>
                by_cases hstar : k' = .star
                · subst k'
                  have ht : F1.HasKind d t .star :=
                    Representability.infer_iff.mp hk
                  have heq : t = a := by
                    simpa [checkAt, analyse, matchesType, hv, hk] using h
                  exact heq ▸ .var hv ht
                · simp [checkAt, analyse, matchesType, hv, hk, hstar] at h
      · intro d g a h
        generalize hv : g[i]? = q
        cases q with
        | none => simp [synth, analyse, hv] at h
        | some t =>
            generalize hk : Representability.inferKind d t = k
            cases k with
            | none => simp [synth, analyse, hv, hk] at h
            | some k' =>
                by_cases hstar : k' = .star
                · subst k'
                  have ht : F1.HasKind d t .star :=
                    Representability.infer_iff.mp hk
                  have heq : t = a := by
                    simpa [synth, analyse, hv, hk] using h
                  exact heq ▸ .var hv ht
                · simp [synth, analyse, hv, hk, hstar] at h
  | app f u ihf ihu =>
      have appSynth :
          ∀ (d : List Kind) (g : List Ty) (a : Ty),
            synth d g (.app f u) = some a →
              F1.HasType d g (.app f u) a := by
        intro d g a h
        cases hf : synth d g f with
        | none =>
            have hf' : (analyse f d g).1 = none := by
              simpa [synth] using hf
            simp [synth, analyse, hf'] at h
        | some tf =>
            have hf' : (analyse f d g).1 = some tf := by
              simpa [synth] using hf
            cases tf with
            | var i => simp [synth, analyse, hf'] at h
            | all k b => simp [synth, analyse, hf'] at h
            | abs k b => simp [synth, analyse, hf'] at h
            | app f' u' => simp [synth, analyse, hf'] at h
            | arr dom cod =>
                cases hu : checkAt d g u dom with
                | false =>
                    have hu' : (analyse u d g).2 dom = false := by
                      simpa [checkAt] using hu
                    simp [synth, analyse, hf', hu'] at h
                | true =>
                    have hu' : (analyse u d g).2 dom = true := by
                      simpa [checkAt] using hu
                    have hfun : F1.HasType d g f (.arr dom cod) :=
                      ihf.2 d g (.arr dom cod) hf
                    have harg : F1.HasType d g u dom :=
                      ihu.1 d g dom hu
                    have happ := F1.HasType.app hfun harg
                    have heq : cod = a := by
                      simpa [synth, analyse, hf', hu'] using h
                    exact heq ▸ happ
      constructor
      · intro d g a h
        cases hs : synth d g (.app f u) with
        | none =>
            change matchesType (synth d g (.app f u)) a = true at h
            rw [hs] at h
            simp [matchesType] at h
        | some b =>
            change matchesType (synth d g (.app f u)) a = true at h
            rw [hs] at h
            have heq : b = a := by
              exact beq_iff_eq.mp (by simpa [matchesType] using h)
            exact heq ▸ appSynth d g b hs
      · intro d g a h
        exact appSynth d g a h
  | lam body ih =>
      constructor
      · intro d g a h
        cases a with
        | var i => simp [checkAt, analyse] at h
        | all k b => simp [checkAt, analyse] at h
        | abs k b => simp [checkAt, analyse] at h
        | app f u => simp [checkAt, analyse] at h
        | arr dom cod =>
            by_cases hk : Representability.inferKind d dom == some .star
            · have hk' : Representability.inferKind d dom = some .star :=
                beq_iff_eq.mp hk
              have hbody : checkAt d (dom :: g) body cod = true := by
                simpa [checkAt, analyse, hk'] using h
              exact .lam (Representability.infer_iff.mp hk')
                (ih.1 d (dom :: g) cod hbody)
            · have hk' : Representability.inferKind d dom ≠ some .star := by
                intro hk'
                apply hk
                exact beq_iff_eq.mpr hk'
              have hkind : Representability.inferKind d dom = some .star := by
                have hh :
                    Representability.inferKind d dom = some .star ∧
                      (analyse body d (dom :: g)).2 cod = true := by
                  simpa [checkAt, analyse] using h
                exact hh.1
              exfalso
              apply hk'
              exact hkind
      · intro d g a h
        simp [synth, analyse] at h

theorem checkAt_sound {d : List Kind} {g : List Ty} {m : Term} {a : Ty}
    (h : checkAt d g m a = true) : F1.HasType d g m a :=
  (analyse_sound m).1 d g a h

theorem synth_sound {d : List Kind} {g : List Ty} {m : Term} {a : Ty}
    (h : synth d g m = some a) : F1.HasType d g m a :=
  (analyse_sound m).2 d g a h

/-! ## Beta-normal arrow completeness -/

mutual

  /-- A neutral beta-normal spine has a typed variable head. -/
  inductive Neutral : List Kind → List Ty → Term → Ty → Prop where
    | var {d : List Kind} {g : List Ty} {i : Nat} {a : Ty} :
        g[i]? = some a → F1.HasKind d a .star → Neutral d g (.var i) a
    | app {d : List Kind} {g : List Ty} {f u : Term} {a b : Ty} :
        Neutral d g f (.arr a b) → Normal d g u a →
          Neutral d g (.app f u) b

  /-- Beta-normal terms in the arrow fragment. -/
  inductive Normal : List Kind → List Ty → Term → Ty → Prop where
    | neutral {d : List Kind} {g : List Ty} {m : Term} {a : Ty} :
        Neutral d g m a → Normal d g m a
    | lam {d : List Kind} {g : List Ty} {m : Term} {a b : Ty} :
        F1.HasKind d a .star → Normal d (a :: g) m b →
          Normal d g (.lam m) (.arr a b)

end

private theorem complete (m : Term) :
    (∀ (d : List Kind) (g : List Ty) (a : Ty),
      Normal d g m a → checkAt d g m a = true) ∧
    (∀ (d : List Kind) (g : List Ty) (a : Ty),
      Neutral d g m a → synth d g m = some a) := by
  induction m with
  | var i =>
      constructor
      · intro d g a h
        cases h with
        | neutral hneutral =>
            cases hneutral with
            | var hlook hk =>
                have hk' := Representability.infer_iff.mpr hk
                simp [checkAt, analyse, matchesType, hlook, hk']
      · intro d g a h
        cases h with
        | var hlook hk =>
            have hk' := Representability.infer_iff.mpr hk
            simp [synth, analyse, hlook, hk']
  | app f u ihf ihu =>
      constructor
      · intro d g a h
        cases h with
        | neutral hneutral =>
            cases hneutral with
            | app hfun harg =>
                have hf := ihf.2 d g _ hfun
                have hu := ihu.1 d g _ harg
                have hf' := hf
                simp only [synth] at hf'
                have hu' := hu
                simp only [checkAt] at hu'
                simp [checkAt, analyse, hf', hu', matchesType]
      · intro d g a h
        cases h with
        | app hfun harg =>
            have hf := ihf.2 d g _ hfun
            have hu := ihu.1 d g _ harg
            have hf' := hf
            simp only [synth] at hf'
            have hu' := hu
            simp only [checkAt] at hu'
            simp [synth, analyse, hf', hu']
  | lam body ih =>
      constructor
      · intro d g a h
        cases h with
        | neutral hneutral =>
            cases hneutral
        | lam hk hbody =>
            have hk' := Representability.infer_iff.mpr hk
            have hb := ih.1 d _ _ hbody
            have hb' := hb
            simp only [checkAt] at hb'
            simp [checkAt, analyse, hk', hb']
      · intro d g a h
        cases h

theorem normal_complete {d : List Kind} {g : List Ty} {m : Term} {a : Ty}
    (h : Normal d g m a) : checkAt d g m a = true :=
  (complete m).1 d g a h

theorem neutral_complete {d : List Kind} {g : List Ty} {m : Term} {a : Ty}
    (h : Neutral d g m a) : synth d g m = some a :=
  (complete m).2 d g a h

theorem normal_sound {d : List Kind} {g : List Ty} {m : Term} {a : Ty}
    (h : Normal d g m a) : F1.HasType d g m a :=
  checkAt_sound (normal_complete h)

/-! ## Closing the recovered target scheme -/

private theorem generalize_many (n : Nat)
    (h : F1.HasType (List.replicate n (.star : Kind) ++ d)
      (g.map (renameDepth n)) m t) :
    F1.HasType d g m (Finite.closeSlots n t) := by
  induction n generalizing d g t with
  | zero => simpa [renameDepth, Finite.closeSlots] using h
  | succ n ih =>
      apply ih
      apply F1.HasType.gen
      simpa [List.replicate_succ, List.map_map, Function.comp_def,
        renameDepth] using h

/-- Open all finite columns, run the structural checker, and close the
ordinary quantifiers again. -/
def check (d : List Kind) (g : List Ty) (m : Term)
    (z : LocalShared.Spec) : Bool :=
  checkAt
    (List.replicate z.inputs.length (.star : Kind) ++ d)
    (g.map (renameDepth z.inputs.length)) m
    (z.body.first z.inputs 0)

/-- Kernel-certified soundness of the executable finite-scheme introduction. -/
theorem sound (h : check d g m z = true) :
    F1.HasType d g m z.target := by
  have hbody : F1.HasType
      (List.replicate z.inputs.length (.star : Kind) ++ d)
      (g.map (renameDepth z.inputs.length)) m
      (z.body.first z.inputs 0) := by
    exact checkAt_sound h
  exact generalize_many z.inputs.length hbody

/-! ## Examples -/

def twoColumnKSpec : LocalShared.Spec where
  inputs := [Finite.unaryIdentity, Finite.unaryIdentity]
  kind := by
    intro i
    have hi : i.val < 2 := by simpa using i.isLt
    have hval : i.val = 0 ∨ i.val = 1 := by omega
    rcases hval with hval | hval
    · have hi' : i = ⟨0, by decide⟩ := Fin.ext hval
      subst i
      exact Finite.first_unaryIdentity []
    · have hi' : i = ⟨1, by decide⟩ := Fin.ext hval
      subst i
      exact Finite.first_unaryIdentity []
  body := .arr (.slot ⟨1, by decide⟩)
    (.arr (.slot ⟨0, by decide⟩) (.slot ⟨1, by decide⟩))

theorem twoColumnK_checked :
    check [] [] Term.kestrel twoColumnKSpec = true := by
  decide

theorem twoColumnK :
    F1.HasType [] [] Term.kestrel twoColumnKSpec.target := by
  exact sound twoColumnK_checked

def applySpec : LocalShared.Spec where
  inputs := [Finite.unaryIdentity]
  kind := by
    intro i
    have hi : i.val = 0 := by simpa using i.isLt
    have hi' : i = ⟨0, by decide⟩ := Fin.ext hi
    subst i
    exact Finite.first_unaryIdentity []
  body := .arr (.arr (.slot ⟨0, by decide⟩) (.slot ⟨0, by decide⟩))
    (.arr (.slot ⟨0, by decide⟩) (.slot ⟨0, by decide⟩))

def applyTerm : Term := .lam (.lam (.app (.var 1) (.var 0)))

theorem apply_checked :
    check [] [] applyTerm applySpec = true := by
  decide

theorem apply_typing :
    F1.HasType [] [] applyTerm applySpec.target := by
  exact sound apply_checked

/- A genuine live neutral lookup at an arrow type, checked before scheme
opening.  The same arbitrary-live-context support is used by `sound`; the
scheme-level K example below also checks in a nonempty well-formed context. -/
def liveArrow : Ty := .arr (.var 0) (.var 0)

theorem liveArrow_kind : F1.HasKind [.star] liveArrow .star := by
  exact .arr (.var rfl) (.var rfl)

theorem live_checked_at :
    checkAt [.star] [liveArrow] (.var 0) liveArrow = true := by
  decide

theorem live_typing_at :
    F1.HasType [.star] [liveArrow] (.var 0) liveArrow := by
  exact checkAt_sound live_checked_at

theorem twoColumnK_nonempty_checked :
    check [.star] [liveArrow] Term.kestrel twoColumnKSpec = true := by
  decide

theorem twoColumnK_nonempty :
    F1.HasType [.star] [liveArrow] Term.kestrel twoColumnKSpec.target := by
  exact sound twoColumnK_nonempty_checked

end SchemeIntro
end Lowering
end FrontierResearch
