import FrontierResearch.Lowering.LocalShared
import FrontierResearch.Lowering.Representability

/-!
# Reading a repeated single-column finite scheme

This module is a deliberately small source-only reader. It recognizes a
normal type of the form

    forall H : (star -> star) -> star, E

where every occurrence in E is an application of the same H to one closed
first-order unary constructor. Arrows and ordinary forall-star nodes may be
nested around the observations. The output is the corresponding one-column
LocalShared.Spec.

The reader is intentionally syntactic. Callers should first pass a canonical
beta-normal form, as ProducersReadback does.
-/
namespace FrontierResearch.Lowering.FiniteRead

open Problem5 Problem5.Omega
open Finite LocalShared

private abbrev high : Kind := Finite.highKind
private abbrev unary : Kind := Finite.unaryKind

private def firstInput : Nat -> Ty -> Option Ty
  | d, .app (.var i) a =>
      if i = d then some a else none
  | d, .arr a b =>
      firstInput d a <|> firstInput d b
  | d, .all .star b =>
      firstInput (d + 1) b
  | _, _ => none

private def parsePattern (g : Ty) : Nat -> Ty -> Option (Finite.SlotExpr [g])
  | d, .app (.var i) a =>
      if i = d ∧ a = g then
        some (.slot ⟨0, by simp⟩)
      else
        none
  | d, .arr a b => do
      let pa ← parsePattern g d a
      let pb ← parsePattern g d b
      return .arr pa pb
  | d, .all .star b => do
      let p ← parsePattern g (d + 1) b
      return .all p
  | _, _ => none

private theorem parsePattern_sound (g : Ty) (d : Nat) (t : Ty)
    (p : Finite.SlotExpr [g])
    (h : parsePattern g d t = some p) :
    t = p.omega [g] d := by
  induction t generalizing d p with
  | var i => simp [parsePattern] at h
  | abs k b => simp [parsePattern] at h
  | app f a =>
      cases f with
      | var i =>
          by_cases hi : i = d <;> by_cases ha : a = g
          · simp [parsePattern, hi, ha] at h
            subst i
            subst a
            cases h
            simp [Finite.SlotExpr.omega]
          · simp [parsePattern, hi, ha] at h
          · simp [parsePattern, hi, ha] at h
          · simp [parsePattern, hi, ha] at h
      | app f a => simp [parsePattern] at h
      | arr f a => simp [parsePattern] at h
      | all k f => simp [parsePattern] at h
      | abs k f => simp [parsePattern] at h
  | arr a b iha ihb =>
      cases ha : parsePattern g d a with
      | none => simp [parsePattern, ha] at h
      | some pa =>
          cases hb : parsePattern g d b with
          | none => simp [parsePattern, ha, hb] at h
          | some pb =>
              simp [parsePattern, ha, hb] at h
              cases h
              simp [Finite.SlotExpr.omega,
                iha d pa ha, ihb d pb hb]
  | all k b ih =>
      cases k with
      | star =>
          cases hb : parsePattern g (d + 1) b with
          | none => simp [parsePattern, hb] at h
          | some p' =>
              simp [parsePattern, hb] at h
              cases h
              simp [Finite.SlotExpr.omega,
                ih (d := d + 1) (p := p') hb]
      | arr j l => simp [parsePattern] at h

def spec (g : Ty) (p : Finite.SlotExpr [g])
    (hg : F1.HasKind [] g unary) : LocalShared.Spec :=
  { inputs := [g]
    kind := by
      intro i
      have hi : i = ⟨0, by simp⟩ := by
        apply Fin.ext
        simp
      simpa [hi] using hg
    body := p }

/-- Read a canonical one-column finite scheme from its raw source type. -/
def readNormal : Ty -> Option LocalShared.Spec
  | .all k body =>
      if _hk : k = high then
        match firstInput 0 body with
        | none => none
        | some g =>
            if hg : Representability.inferKind [] g = some unary then
              match parsePattern g 0 body with
              | none => none
              | some p => some (spec g p (Representability.infer_iff.mp hg))
            else none
      else none
  | _ => none

theorem readNormal_sound {n : Ty} {z : LocalShared.Spec}
    (h : readNormal n = some z) :
    n = z.source := by
  cases n with
  | var i => simp [readNormal] at h
  | arr a b => simp [readNormal] at h
  | abs k b => simp [readNormal] at h
  | app f a => simp [readNormal] at h
  | all k body =>
      by_cases hk : k = high
      · subst k
        cases hi : firstInput 0 body with
        | none => simp [readNormal, hi] at h
        | some g =>
            by_cases hg : Representability.inferKind [] g = some unary
            · cases hp : parsePattern g 0 body with
              | none => simp [readNormal, hi, hg, hp] at h
              | some p =>
                  simp [readNormal, hi, hg, hp] at h
                  cases h
                  have hs := parsePattern_sound g 0 body p hp
                  simp [LocalShared.Spec.source, spec,
                    FiniteClients.highScheme, hs]
            · simp [readNormal, hi, hg] at h
      · simp [readNormal, hk] at h

theorem readNormal_conv {n : Ty} {z : LocalShared.Spec}
    (h : readNormal n = some z) : Conv n z.source :=
  (readNormal_sound h) ▸ Conv.refl

private theorem firstInput_omega (g : Ty) (d : Nat)
    (p : Finite.SlotExpr [g]) :
    firstInput d (p.omega [g] d) = some g := by
  induction p generalizing d with
  | slot i =>
      have hi : i = ⟨0, by simp⟩ := by
        apply Fin.ext
        simp
      subst i
      simp [Finite.SlotExpr.omega, firstInput]
  | arr a b iha ihb =>
      simp [Finite.SlotExpr.omega, firstInput, iha, ihb]
  | all p ih =>
      simp [Finite.SlotExpr.omega, firstInput, ih]

private theorem parsePattern_omega (g : Ty) (d : Nat)
    (p : Finite.SlotExpr [g]) :
    parsePattern g d (p.omega [g] d) = some p := by
  induction p generalizing d with
  | slot i =>
      have hi : i = ⟨0, by simp⟩ := by
        apply Fin.ext
        simp
      subst i
      simp [Finite.SlotExpr.omega, parsePattern]
  | arr a b iha ihb =>
      simp [Finite.SlotExpr.omega, parsePattern, iha, ihb]
  | all p ih =>
      simp [Finite.SlotExpr.omega, parsePattern, ih]

theorem readNormal_roundtrip (g : Ty) (hg : F1.HasKind [] g unary)
    (p : Finite.SlotExpr [g]) :
    readNormal (FiniteClients.highScheme [g] p) = some (spec g p hg) := by
  induction p with
  | slot i =>
      have hi : i = ⟨0, by simp⟩ := by
        apply Fin.ext
        simp
      subst i
      simp [FiniteClients.highScheme, Finite.SlotExpr.omega,
        readNormal, firstInput, parsePattern, spec,
        Representability.infer_iff.mpr hg]
  | arr a b iha ihb =>
      simp only [FiniteClients.highScheme, Finite.SlotExpr.omega]
      have hfa := firstInput_omega g 0 a
      have hfb := firstInput_omega g 0 b
      have hpa := parsePattern_omega g 0 a
      have hpb := parsePattern_omega g 0 b
      simp [readNormal, firstInput, parsePattern, hfa, hfb, hpa, hpb,
        spec, Representability.infer_iff.mpr hg]
  | all p ih =>
      simp only [FiniteClients.highScheme, Finite.SlotExpr.omega]
      have hf := firstInput_omega g 1 p
      have hp := parsePattern_omega g 1 p
      simp [readNormal, firstInput, parsePattern, hf, hp, spec,
        Representability.infer_iff.mpr hg]

def repeated (g : Ty) : Ty :=
  FiniteClients.highScheme [g]
    (.arr (.slot ⟨0, by simp⟩)
      (.arr (.slot ⟨0, by simp⟩) (.slot ⟨0, by simp⟩)))

theorem repeated_read (g : Ty) (hg : F1.HasKind [] g unary) :
    readNormal (repeated g) =
      some (spec g
        (.arr (.slot ⟨0, by simp⟩)
          (.arr (.slot ⟨0, by simp⟩) (.slot ⟨0, by simp⟩))) hg) := by
  exact readNormal_roundtrip g hg _

def distinct (g h : Ty) : Ty :=
  .all high (.arr (.app (.var 0) g) (.app (.var 0) h))

theorem distinct_rejected (g h : Ty)
    (hg : Representability.inferKind [] g = some unary)
    (hne : h ≠ g) :
    readNormal (distinct g h) = none := by
  simp [distinct, readNormal, firstInput, parsePattern, hg, hne]

def openInput : Ty :=
  .all high (.all unary
    (.arr (.app (.var 1) (.var 0)) (.app (.var 1) (.var 0))))

theorem open_input_rejected :
    readNormal openInput = none := by
  rfl

end FrontierResearch.Lowering.FiniteRead
