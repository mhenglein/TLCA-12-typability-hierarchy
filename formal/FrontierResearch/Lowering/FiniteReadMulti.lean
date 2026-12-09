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
  | [], seen => seen
  | x :: xs, seen =>
      if inputMem x.ty seen then
        dedupGo xs seen
      else
        dedupGo xs (seen ++ [x])

private def dedupInputs (xs : List Input) : List Input :=
  dedupGo xs []

private def occurs (g : Ty) : List Input → Prop
  | [] => False
  | x :: xs => x.ty = g ∨ occurs g xs

private theorem inputMem_iff (g : Ty) (xs : List Input) :
    inputMem g xs = true ↔ occurs g xs := by
  induction xs with
  | nil => simp [inputMem, occurs]
  | cons x xs ih =>
      by_cases h : x.ty = g
      · simp [inputMem, occurs, h]
      · simp [inputMem, occurs, h, ih, eq_comm]

private theorem occurs_append (g : Ty) (xs ys : List Input) :
    occurs g (xs ++ ys) ↔ occurs g xs ∨ occurs g ys := by
  induction xs with
  | nil => simp [occurs]
  | cons x xs ih => simp [occurs, ih, or_assoc]

private theorem dedupGo_occurs (g : Ty) (xs seen : List Input) :
    occurs g xs ∨ occurs g seen → occurs g (dedupGo xs seen) := by
  induction xs generalizing seen with
  | nil =>
      intro h
      simpa [dedupGo, occurs] using h
  | cons x xs ih =>
      intro h
      by_cases hm : inputMem x.ty seen = true
      · have hseen : occurs x.ty seen := (inputMem_iff x.ty seen).mp hm
        have h' : occurs g xs ∨ occurs g seen := by
          rcases h with hxs | hseen0
          · rcases hxs with hx | htail
            · exact Or.inr (by simpa [← hx] using hseen)
            · exact Or.inl htail
          · exact Or.inr hseen0
        simpa [dedupGo, hm] using ih seen h'
      · have hnew : ¬ occurs x.ty seen := by
          intro hs
          exact hm ((inputMem_iff x.ty seen).mpr hs)
        have h' : occurs g xs ∨ occurs g (seen ++ [x]) := by
          rcases h with hxs | hseen0
          · rcases hxs with hx | htail
            · exact Or.inr ((occurs_append g seen [x]).2
                (Or.inr (by exact Or.inl hx)))
            · exact Or.inl htail
          · exact Or.inr ((occurs_append g seen [x]).2 (Or.inl hseen0))
        simpa [dedupGo, hm] using ih (seen ++ [x]) h'

private theorem dedupInputs_occurs (g : Ty) (xs : List Input)
    (h : occurs g xs) : occurs g (dedupInputs xs) :=
  dedupGo_occurs g xs [] (Or.inl h)

private def inputIndex (g : Ty) : List Input → Option Nat
  | [] => none
  | x :: xs =>
      if x.ty = g then some 0 else
        (inputIndex g xs).map Nat.succ

private theorem inputIndex_exists (g : Ty) (xs : List Input)
    (h : occurs g xs) : ∃ i, inputIndex g xs = some i := by
  induction xs with
  | nil => cases h
  | cons x xs ih =>
      by_cases he : x.ty = g
      · subst g
        exact ⟨0, by simp [inputIndex]⟩
      · obtain ⟨i, hi⟩ := ih (by
          rcases h with hhead | htail
          · exact (he hhead).elim
          · exact htail)
        refine ⟨i + 1, ?_⟩
        simp [inputIndex, he, hi]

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

private theorem slotAt_exists (g : Ty) (xs : List Input)
    (h : occurs g xs) : ∃ i, slotAt g xs = some i := by
  obtain ⟨j, hj⟩ := inputIndex_exists g xs h
  have hb := inputIndex_bound g xs j hj
  refine ⟨⟨j, hb⟩, ?_⟩
  simp [slotAt, hj, hb]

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

def Covered (orig : List Ty) (xs : List Input) :
    Finite.SlotExpr orig → Prop
  | .slot i => occurs (orig.get i) xs
  | .arr a b => Covered orig xs a ∧ Covered orig xs b
  | .all b => Covered orig xs b

theorem build_complete_covered (d : Nat) (orig : List Ty)
    (xs : List Input) (p : Finite.SlotExpr orig)
    (hc : Covered orig xs p) :
    ∃ q, build d xs (p.omega orig d) = some q := by
  induction p generalizing d with
  | slot i =>
      obtain ⟨j, hj⟩ := slotAt_exists (orig.get i) xs hc
      refine ⟨.slot j, ?_⟩
      have hm := congrArg
        (Option.map (fun j => (Finite.SlotExpr.slot j :
          Finite.SlotExpr (inputTypes xs)))) hj
      simpa [build, Finite.SlotExpr.omega] using hm
  | arr a b iha ihb =>
      obtain ⟨ha, hb⟩ := hc
      obtain ⟨qa, hqa⟩ := iha d ha
      obtain ⟨qb, hqb⟩ := ihb d hb
      refine ⟨.arr qa qb, ?_⟩
      simp [build, Finite.SlotExpr.omega, hqa, hqb]
  | all b ih =>
      obtain ⟨q, hq⟩ := ih (d := d + 1) hc
      refine ⟨.all q, ?_⟩
      simp [build, Finite.SlotExpr.omega, hq]

private theorem covered_append_dedup (orig : List Ty) (xs ys : List Input)
    (p : Finite.SlotExpr orig) (hc : Covered orig xs p) :
    Covered orig (dedupInputs (xs ++ ys)) p := by
  induction p with
  | slot i =>
      exact dedupInputs_occurs (orig.get i) (xs ++ ys)
        ((occurs_append (orig.get i) xs ys).2 (Or.inl hc))
  | arr a b iha ihb =>
      exact ⟨iha hc.1, ihb hc.2⟩
  | all b ih => exact ih hc

private theorem covered_dedup (orig : List Ty) (xs : List Input)
    (p : Finite.SlotExpr orig) (hc : Covered orig xs p) :
    Covered orig (dedupInputs xs) p := by
  simpa using covered_append_dedup orig xs [] p hc

private theorem covered_append_dedup_right (orig : List Ty)
    (xs ys : List Input) (p : Finite.SlotExpr orig) (hc : Covered orig ys p) :
    Covered orig (dedupInputs (xs ++ ys)) p := by
  induction p with
  | slot i =>
      exact dedupInputs_occurs (orig.get i) (xs ++ ys)
        ((occurs_append (orig.get i) xs ys).2 (Or.inr hc))
  | arr a b iha ihb =>
      exact ⟨iha hc.1, ihb hc.2⟩
  | all b ih => exact ih hc

theorem gather_covers (orig : List Ty)
    (hk : ∀ i : Fin orig.length, F1.HasKind [] (orig.get i) unary)
    (d : Nat) (p : Finite.SlotExpr orig) :
    ∃ xs, gather d (p.omega orig d) = some xs ∧ Covered orig xs p := by
  induction p generalizing d with
  | slot i =>
      let hi : F1.HasKind [] (orig.get i) unary := hk i
      let hInfer := Representability.infer_iff.mpr hi
      refine ⟨[⟨orig.get i, hi⟩], ?_, ?_⟩
      · change gather d (.app (.var d) (orig.get i)) =
          some [⟨orig.get i, hi⟩]
        simp [gather, hInfer]
        change Representability.inferKind [] (orig.get i) = some unary
        exact hInfer
      · exact Or.inl rfl
  | arr a b iha ihb =>
      obtain ⟨xs, hxs, hca⟩ := iha d
      obtain ⟨ys, hys, hcb⟩ := ihb d
      refine ⟨dedupInputs (xs ++ ys), ?_, ?_⟩
      · simp [Finite.SlotExpr.omega, gather, hxs, hys]
      · exact ⟨covered_append_dedup orig xs ys a hca,
          covered_append_dedup_right orig xs ys b hcb⟩
  | all b ih =>
      obtain ⟨xs, hxs, hcb⟩ := ih (d := d + 1)
      refine ⟨dedupInputs xs, ?_, ?_⟩
      · simp [Finite.SlotExpr.omega, gather, hxs]
      · exact covered_dedup orig xs b hcb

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

theorem readNormal_spec_some (z : LocalShared.Spec) :
    (readNormal z.source).isSome = true := by
  obtain ⟨xs, hg, hc⟩ :=
    gather_covers z.inputs z.kind 0 z.body
  obtain ⟨p, hp⟩ :=
    build_complete_covered 0 z.inputs xs z.body hc
  change (readNormal (FiniteClients.highScheme z.inputs z.body)).isSome = true
  simp [readNormal, FiniteClients.highScheme, hg, hp]

def openInput : Ty :=
  .all high (.app (.var 0) (.abs unary (.var 2)))

theorem open_input_rejected :
    readNormal openInput = none := by
  rfl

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
