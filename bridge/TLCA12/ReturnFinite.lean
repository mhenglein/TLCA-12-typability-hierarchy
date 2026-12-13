import TLCA12.ReturnTest

/-! Check a proposed circuit from its finite port list. No vertex
enumeration is required once the list is fixed. -/
namespace TLCA12.Offset.Return
open Scheme

variable {X E : Type} [DecidableEq X] {D : Alphabet X} {f g : E → List X}
  {es : List E} {a b c d : X}

def letters (f g : E → List X) (es : List E) :=
  es.flatMap (fun e => f e ++ g e)

private theorem restrictPass
    (h : ∀ x ∈ letters f g es, (x = a ∨ x = b) ↔ (x = c ∨ x = d)) (p : List X) :
    pass a b f g es p = pass c d f g es p := by
  induction es generalizing p with
  | nil => rfl
  | cons e es ih =>
    have support (x) (hx : x ∈ f e ++ g e) : x ∈ letters f g (e::es) :=
      List.mem_flatMap.mpr ⟨e,List.mem_cons_self,hx⟩
    have eq (u : List X) (le : ∀ x ∈ u, x ∈ f e ++ g e) :
        watch a b u = watch c d u := by
      unfold watch
      apply List.filter_congr
      intro x hx
      simp [h x (support _ (le _ hx))]
    have tail : ∀ x ∈ letters f g es, (x = a ∨ x = b) ↔ (x = c ∨ x = d) := by
      intro x hx
      apply h
      simp only [letters,List.flatMap_cons,List.mem_append]
      exact .inr hx
    simp only [pass,eq (f e) (fun _ hx => List.mem_append_left _ hx),
      eq (g e) (fun _ hx => List.mem_append_right _ hx),ih tail]

private theorem absent (ha : a ∉ letters f g es) (hb : b ∉ letters f g es) :
    pass a b f g es [] = true := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    simp only [letters,List.flatMap_cons,List.mem_append,not_or] at ha hb
    have nil : watch a b (g e) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro x hx
      have ne : x ≠ a := fun eq => ha.1.2 (eq ▸ hx)
      have nf : x ≠ b := fun eq => hb.1.2 (eq ▸ hx)
      simp [ne,nf]
    simp [pass,nil,ih ha.2 hb.2]

def check (D : Alphabet X) [DecidableRel D.dep] (f g : E → List X) (es : List E) : Bool :=
  let cs := letters f g es
  cs.all fun a => cs.all fun b => !decide (D.dep a b) || pass a b f g (es ++ es) []

theorem check_iff [DecidableRel D.dep] : check D f g es = true ↔ Twice D f g es := by
  rw [scan_iff]
  simp only [check,List.all_eq_true,Bool.or_eq_true,Bool.not_eq_true',decide_eq_false_iff_not]
  constructor
  · intro ok a b dep
    have mem (x : X) : x ∈ letters f g (es ++ es) ↔ x ∈ letters f g es := by
      simp [letters]
    by_cases ha : a ∈ letters f g es
    · by_cases hb : b ∈ letters f g es
      · exact (ok a ha b hb).resolve_left (fun no => no dep)
      · have diag := (ok a ha a ha).resolve_left (fun no => no (D.same a))
        rw [← diag]
        apply restrictPass
        intro x hx
        have ne : x ≠ b := fun eq => hb (eq ▸ (mem x).mp hx)
        simp [ne]
    · by_cases hb : b ∈ letters f g es
      · have diag := (ok b hb b hb).resolve_left (fun no => no (D.same b))
        rw [← diag]
        apply restrictPass
        intro x hx
        have ne : x ≠ a := fun eq => ha (eq ▸ (mem x).mp hx)
        simp [ne]
      · exact absent (mt (mem a).mp ha) (mt (mem b).mp hb)
  · intro h a _ b _
    by_cases dep : D.dep a b
    · exact .inr (h a b dep)
    · exact .inl dep

end TLCA12.Offset.Return
