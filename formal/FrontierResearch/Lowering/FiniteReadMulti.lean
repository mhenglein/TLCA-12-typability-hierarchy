import FrontierResearch.Lowering.LocalShared
import FrontierResearch.Lowering.Representability

namespace FrontierResearch.Lowering.FiniteReadMulti

open Problem5 Problem5.Omega
open Finite LocalShared

private abbrev high : Kind := Finite.highKind
private abbrev unary : Kind := Finite.unaryKind

structure Input where
  ty : Ty
  kind : F1.HasKind [] ty unary

def inputTypes (xs : List Input) : List Ty := xs.map Input.ty

theorem inputTypes_kind (xs : List Input) :
    ∀ i : Fin (inputTypes xs).length,
      F1.HasKind [] ((inputTypes xs).get i) unary := by
  intro i
  let j : Fin xs.length := ⟨i.val, by simpa [inputTypes] using i.isLt⟩
  change F1.HasKind [] (inputTypes xs)[i.val] unary
  have hm : (inputTypes xs)[i.val] = Input.ty xs[j.val] := by
    simpa [inputTypes, j] using
      (List.getElem_map Input.ty (l := xs) (i := i.val) (h := j.isLt))
  rw [hm]
  exact (xs.get j).kind

private def inputMem (g : Ty) : List Input → Bool
  | [] => false
  | x :: xs => if x.ty = g then true else inputMem g xs

private def dedupGo : List Input → List Input → List Input
  | [], _ => []
  | x :: xs, seen =>
      if inputMem x.ty seen then
        dedupGo xs seen
      else
        x :: dedupGo xs (x :: seen)

private def dedupInputs (xs : List Input) : List Input :=
  dedupGo xs []

private def inputIndex (g : Ty) : List Input → Option Nat
  | [] => none
  | x :: xs =>
      if x.ty = g then some 0 else
        (inputIndex g xs).map Nat.succ

private theorem inputIndex_bound (g : Ty) (xs : List Input) (i : Nat)
    (h : inputIndex g xs = some i) : i < (inputTypes xs).length := by
  induction xs generalizing i with
  | nil => simp [inputIndex] at h
  | cons x xs ih =>
      by_cases he : x.ty = g
      · simp [inputIndex, he] at h
        subst i
        simp [inputTypes]
      · cases hi : inputIndex g xs with
        | none => simp [inputIndex, he, hi] at h
        | some j =>
            simp [inputIndex, he, hi] at h
            cases h
            simpa [inputTypes] using Nat.succ_lt_succ (ih j hi)

private theorem inputIndex_value (g : Ty) (xs : List Input) (i : Nat)
    (h : inputIndex g xs = some i) :
    (inputTypes xs).get ⟨i, inputIndex_bound g xs i h⟩ = g := by
  induction xs generalizing i with
  | nil => simp [inputIndex] at h
  | cons x xs ih =>
      by_cases he : x.ty = g
      · simp [inputIndex, he] at h
        subst i
        simpa [he]
      · cases hi : inputIndex g xs with
        | none => simp [inputIndex, he, hi] at h
        | some j =>
            simp [inputIndex, he, hi] at h
            cases h
            simpa [inputTypes] using ih j hi

private def slotAt (g : Ty) (xs : List Input) : Option (Fin (inputTypes xs).length) :=
  match inputIndex g xs with
  | none => none
  | some i =>
      if hi : i < (inputTypes xs).length then some ⟨i, hi⟩ else none

private theorem slotAt_value (g : Ty) (xs : List Input) (i : Fin (inputTypes xs).length)
    (h : slotAt g xs = some i) :
    (inputTypes xs).get i = g := by
  unfold slotAt at h
  cases hi : inputIndex g xs with
  | none => simp [hi] at h
  | some j =>
      by_cases hj : j < (inputTypes xs).length
      · simp [hi, hj] at h
        subst i
        exact inputIndex_value g xs j hi
      · simp [hi, hj] at h

inductive Raw where
  | slot (i : Nat)
  | arr (a b : Raw)
  | all (body : Raw)

private def gather (d : Nat) : Ty → Option (List Input)
  | .app (.var i) g =>
      if hi : i = d then
        if hg : Representability.inferKind [] g = some unary then
          some [⟨g, Representability.infer_iff.mp hg⟩]
        else none
      else none
  | .arr a b => do
      let xs ← gather d a
      let ys ← gather d b
      return dedupInputs (xs ++ ys)
  | .all .star b => (gather (d + 1) b).map dedupInputs
  | _ => none

private def build (d : Nat) (xs : List Input) : Ty → Option (Finite.SlotExpr (inputTypes xs))
  | .app (.var i) g =>
      if hi : i = d then
        (slotAt g xs).map (fun j => .slot j)
      else none
  | .arr a b => do
      let pa ← build d xs a
      let pb ← build d xs b
      return .arr pa pb
  | .all .star b => do
      let p ← build (d + 1) xs b
      return .all p
  | _ => none

def Readable (xs : List Input) :
    Finite.SlotExpr (inputTypes xs) → Prop
  | .slot i => ∃ j, slotAt ((inputTypes xs).get i) xs = some j
  | .arr a b => Readable xs a ∧ Readable xs b
  | .all b => Readable xs b

theorem build_complete (d : Nat) (xs : List Input)
    (p : Finite.SlotExpr (inputTypes xs))
    (hp : Readable xs p) :
    ∃ q, build d xs (p.omega (inputTypes xs) d) = some q := by
  induction p generalizing d with
  | slot i =>
      obtain ⟨j, hj⟩ := hp
      refine ⟨.slot j, ?_⟩
      have hm := congrArg
        (Option.map (fun j => (Finite.SlotExpr.slot j :
          Finite.SlotExpr (inputTypes xs)))) hj
      simpa [build, Finite.SlotExpr.omega] using hm
  | arr a b iha ihb =>
      obtain ⟨ha, hb⟩ := hp
      obtain ⟨qa, hqa⟩ := iha d ha
      obtain ⟨qb, hqb⟩ := ihb d hb
      refine ⟨.arr qa qb, ?_⟩
      simp [build, Finite.SlotExpr.omega, hqa, hqb]
  | all b ih =>
      obtain ⟨q, hq⟩ := ih (d := d + 1) hp
      refine ⟨.all q, ?_⟩
      simp [build, Finite.SlotExpr.omega, hq]

private theorem build_sound (d : Nat) (xs : List Input) (t : Ty)
    (p : Finite.SlotExpr (inputTypes xs))
    (h : build d xs t = some p) :
    t = p.omega (inputTypes xs) d := by
  induction t generalizing d p with
  | var i => simp [build] at h
  | abs k b => simp [build] at h
  | app f a =>
      cases f with
      | var i =>
          by_cases hi : i = d
          · simp [build, hi] at h
            cases hs : slotAt a xs with
            | none => simp [hs] at h
            | some j =>
                simp [build, hi, hs] at h
                cases h
                simpa [Finite.SlotExpr.omega, hi] using
                  congrArg (Ty.app (.var d)) (slotAt_value a xs j hs).symm
          · simp [build, hi] at h
      | arr _ _ => simp [build] at h
      | all _ _ => simp [build] at h
      | abs _ _ => simp [build] at h
      | app _ _ => simp [build] at h
  | arr a b iha ihb =>
      cases ha : build d xs a with
      | none => simp [build, ha] at h
      | some pa =>
          cases hb : build d xs b with
          | none => simp [build, ha, hb] at h
          | some pb =>
              simp [build, ha, hb] at h
              cases h
              simp [Finite.SlotExpr.omega,
                iha d pa ha, ihb d pb hb]
  | all k b ih =>
      cases k with
      | star =>
          cases hb : build (d + 1) xs b with
          | none => simp [build, hb] at h
          | some p' =>
              simp [build, hb] at h
              cases h
              simp [Finite.SlotExpr.omega,
                ih (d := d + 1) (p := p') hb]
      | arr j l => simp [build] at h

def readNormal : Ty → Option LocalShared.Spec
  | .all k body =>
      if _hk : k = high then
        match gather 0 body with
        | none => none
        | some xs =>
            match build 0 xs body with
            | none => none
            | some p =>
                some
                  { inputs := inputTypes xs
                    kind := inputTypes_kind xs
                    body := p }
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
        cases hg : gather 0 body with
        | none => simp [readNormal, hg] at h
        | some xs =>
            cases hp : build 0 xs body with
            | none => simp [readNormal, hg, hp] at h
            | some p =>
                simp [readNormal, hg, hp] at h
                cases h
                have hs := build_sound 0 xs body p hp
                simp [LocalShared.Spec.source,
                  FiniteClients.highScheme, hs]
      · simp [readNormal, hk] at h

theorem readNormal_conv {n : Ty} {z : LocalShared.Spec}
    (h : readNormal n = some z) : Conv n z.source :=
  (readNormal_sound h) ▸ Conv.refl

def distinctType (g h : Ty) : Ty :=
  .all high (.arr (.app (.var 0) g) (.app (.var 0) h))

def twoBody (g h : Ty) : Finite.SlotExpr [g, h] :=
  .arr (.slot ⟨0, by simp⟩) (.slot ⟨1, by simp⟩)

def twoSpec (g h : Ty) (hg : F1.HasKind [] g unary)
    (hh : F1.HasKind [] h unary) : LocalShared.Spec :=
  { inputs := [g, h]
    kind := by
      intro i
      have hi : i.val < 2 := by simpa using i.isLt
      have cases : i.val = 0 ∨ i.val = 1 := by omega
      rcases cases with h0 | h1
      · have : i = ⟨0, by simp⟩ := Fin.ext h0
        subst i
        simpa using hg
      · have : i = ⟨1, by simp⟩ := Fin.ext h1
        subst i
        simpa using hh
    body := twoBody g h }

theorem distinct_accepted (g h : Ty)
    (hg : F1.HasKind [] g unary) (hh : F1.HasKind [] h unary)
    (hne : h ≠ g) :
    readNormal (distinctType g h) = some (twoSpec g h hg hh) := by
  let hgi := Representability.infer_iff.mpr hg
  let hhi := Representability.infer_iff.mpr hh
  have hne' : g ≠ h := Ne.symm hne
  unfold distinctType readNormal
  simp [gather, dedupInputs, dedupGo, inputMem, build, slotAt,
    inputIndex, inputTypes, hgi, hhi, hne, hne']
  rfl

def kType (g h : Ty) : Ty :=
  .all high
    (.arr (.app (.var 0) g)
      (.arr (.app (.var 0) h) (.app (.var 0) g)))

def kBody (g h : Ty) : Finite.SlotExpr [g, h] :=
  .arr (.slot ⟨0, by simp⟩)
    (.arr (.slot ⟨1, by simp⟩) (.slot ⟨0, by simp⟩))

def kSpec (g h : Ty) (hg : F1.HasKind [] g unary)
    (hh : F1.HasKind [] h unary) : LocalShared.Spec :=
  { inputs := [g, h]
    kind := twoSpec g h hg hh |>.kind
    body := kBody g h }

theorem k_accepted (g h : Ty)
    (hg : F1.HasKind [] g unary) (hh : F1.HasKind [] h unary)
    (hne : h ≠ g) :
    readNormal (kType g h) = some (kSpec g h hg hh) := by
  let hgi := Representability.infer_iff.mpr hg
  let hhi := Representability.infer_iff.mpr hh
  have hne' : g ≠ h := Ne.symm hne
  unfold kType readNormal
  simp [gather, dedupInputs, dedupGo, inputMem, build, slotAt,
    inputIndex, inputTypes, kBody, kSpec, hgi, hhi, hne, hne']
  rfl

def aliasType (g : Ty) : Ty := kType g g

def aliasSpec (g : Ty) (hg : F1.HasKind [] g unary) : LocalShared.Spec :=
  { inputs := [g]
    kind := by
      intro i
      have hi : i = ⟨0, by simp⟩ := by
        apply Fin.ext
        simp
      simpa [hi] using hg
    body := .arr (.slot ⟨0, by simp⟩)
      (.arr (.slot ⟨0, by simp⟩) (.slot ⟨0, by simp⟩)) }

theorem aliases_accepted (g : Ty) (hg : F1.HasKind [] g unary) :
    readNormal (aliasType g) = some (aliasSpec g hg) := by
  unfold aliasType aliasSpec kType readNormal
  simp [gather, dedupInputs, dedupGo, inputMem, build, slotAt,
    inputIndex, inputTypes, Representability.infer_iff.mpr hg]
  rfl

end FrontierResearch.Lowering.FiniteReadMulti
