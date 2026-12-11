import FrontierResearch.Lowering.TransportFamily
import FrontierResearch.Lowering.FiniteReadMulti
import FrontierResearch.Lowering.PointwiseCalls
import FrontierResearch.Lowering.ObserverPairs

/-!
# Canonical finite observation tables

The table is made from the normal form of each supplied closed unary input.
eraseDups keeps the first representative of each conversion class. The table
therefore has a stable finite index, while mem_iff_convertible still talks
about the original inputs.

This module only canonicalises the input family. It does not claim that a
source derivation has the shape accepted by the finite reader.
-/
namespace FrontierResearch.Lowering.CanonicalSlotTable

open Problem5 Problem5.Omega
open ConversionNormal ConversionKeys
open TransportFamily
open LocalKinding
open ObserverPairs

abbrev unary : Kind := Finite.unaryKind

def canonical {n : Nat} (args : Fin n -> Ty)
    (hk : forall i, F1.HasKind [] (args i) unary) (i : Fin n) : Ty :=
  (key (F1.Embedding.hasKind_embed (hk i))).val

def rows {n : Nat} (args : Fin n -> Ty)
    (hk : forall i, F1.HasKind [] (args i) unary) : List Ty :=
  (List.ofFn (canonical args hk)).eraseDups

theorem rows_nodup {n : Nat} (args : Fin n -> Ty)
    (hk : forall i, F1.HasKind [] (args i) unary) :
    (rows args hk).Nodup := by
  exact PointwiseCalls.distinct_keys (List.ofFn (canonical args hk))

theorem canonical_kind {n : Nat} (args : Fin n -> Ty)
    (hk : forall i, F1.HasKind [] (args i) unary) (i : Fin n) :
    F1.HasKind [] (canonical args hk i) unary := by
  exact (F1.conv_wellKinded
    (ConversionReflection.key_in_f1 (hk i))).2

theorem canonical_normal {n : Nat} (args : Fin n -> Ty)
    (hk : forall i, F1.HasKind [] (args i) unary) (i : Fin n) :
    BetaNormal (canonical args hk i) :=
  (key (F1.Embedding.hasKind_embed (hk i))).property.1

theorem canonical_mem {n : Nat} (args : Fin n -> Ty)
    (hk : forall i, F1.HasKind [] (args i) unary) (i : Fin n) :
    canonical args hk i ∈ rows args hk := by
  apply List.mem_eraseDups.mpr
  exact List.mem_ofFn.mpr ⟨i, rfl⟩

theorem mem_iff_canonical {n : Nat} (args : Fin n -> Ty)
    (hk : forall i, F1.HasKind [] (args i) unary) (x : Ty) :
    x ∈ rows args hk ↔ ∃ i, x = canonical args hk i := by
  constructor
  · intro h
    obtain h' := List.mem_eraseDups.mp h
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp h'
    exact ⟨i, rfl⟩
  · rintro ⟨i, rfl⟩
    exact canonical_mem args hk i

theorem row_info {n : Nat} (args : Fin n -> Ty)
    (hk : forall i, F1.HasKind [] (args i) unary) {x : Ty}
    (hx : x ∈ rows args hk) :
    F1.HasKind [] x unary ∧ BetaNormal x := by
  obtain ⟨i, rfl⟩ := (mem_iff_canonical args hk x).mp hx
  exact ⟨canonical_kind args hk i, canonical_normal args hk i⟩

theorem mem_iff_convertible {n : Nat} (args : Fin n -> Ty)
    (hk : forall i, F1.HasKind [] (args i) unary) {x : Ty}
    (hx : F1.HasKind [] x unary) (hn : BetaNormal x) :
    x ∈ rows args hk ↔ ∃ i, Conv x (args i) := by
  constructor
  · intro h
    obtain ⟨i, rfl⟩ := (mem_iff_canonical args hk x).mp h
    exact ⟨i, Conv.sym (key (F1.Embedding.hasKind_embed (hk i))).property.2⟩
  · rintro ⟨i, hconv⟩
    have xkey : (key (F1.Embedding.hasKind_embed hx)).val =
        (key (F1.Embedding.hasKind_embed (hk i))).val :=
      (key_eq_iff (F1.Embedding.hasKind_embed hx)
        (F1.Embedding.hasKind_embed (hk i))).mpr hconv
    have xkey_id : (key (F1.Embedding.hasKind_embed hx)).val = x :=
      key_of_normal (F1.Embedding.hasKind_embed hx) hn .refl
    apply (mem_iff_canonical args hk x).mpr
    exact ⟨i, xkey_id.symm.trans xkey⟩

theorem row_positions {n : Nat} (args : Fin n -> Ty)
    (hk : forall i, F1.HasKind [] (args i) unary)
    (i j : Fin (rows args hk).length) :
    Conv ((rows args hk).get i) ((rows args hk).get j) <-> i = j := by
  constructor
  · intro h
    have hi := row_info args hk (List.get_mem (rows args hk) i)
    have hj := row_info args hk (List.get_mem (rows args hk) j)
    have eq : (rows args hk).get i = (rows args hk).get j :=
      same_normal hi.2 hj.2 h
    apply Fin.ext
    exact (List.Nodup.idxOf_getElem (rows_nodup args hk) i.val i.isLt).symm.trans
      ((congrArg (rows args hk).idxOf eq).trans
        (List.Nodup.idxOf_getElem (rows_nodup args hk) j.val j.isLt))
  · intro h
    cases h
    exact .refl

theorem empty {args : Fin 0 -> Ty} (hk : forall i, F1.HasKind [] (args i) unary) :
    rows args hk = [] := by
  rfl

def normalizedSourceRows (source : Ty) : Option (List Ty) :=
  (FiniteReadMulti.readNormal source).map LocalShared.Spec.inputs

theorem normalizedSourceRows_sound {source : Ty} {xs : List Ty}
    (h : normalizedSourceRows source = some xs) :
    ∃ z : LocalShared.Spec, source = z.source ∧ xs = z.inputs := by
  simp only [normalizedSourceRows, Option.map_eq_some_iff] at h
  obtain ⟨z, hz, hxs⟩ := h
  exact ⟨z, FiniteReadMulti.readNormal_sound hz, hxs.symm⟩

def duplicateInputs : Fin 3 -> Ty
  | ⟨0, _⟩ => Conversion.identity
  | ⟨1, _⟩ => Conversion.expanded
  | _ => Conversion.identity

theorem duplicateInputs_kind (i : Fin 3) :
    F1.HasKind [] (duplicateInputs i) unary := by
  match i with
  | ⟨0, _⟩ => exact Conversion.identity_kind
  | ⟨1, _⟩ => exact Conversion.expanded_kind
  | ⟨_ + 2, _⟩ => exact Conversion.identity_kind

def duplicateRows : List Ty := rows duplicateInputs duplicateInputs_kind

#guard duplicateRows == [Conversion.identity]
#guard rows (fun i : Fin 0 => i.elim0) (fun i => i.elim0) == []

end FrontierResearch.Lowering.CanonicalSlotTable
